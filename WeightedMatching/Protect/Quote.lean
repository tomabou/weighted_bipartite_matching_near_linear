import WeightedMatching.Protect.Multiply

namespace WM.Protect.P
open Scale Robust Lift Expansion Machine Machine.Code Trie Tree
noncomputable section

abbrev Info := ℕ × ℝ × ℝ × ℝ
abbrev Piece := (Info × Arcs) × Arc ℝ
def info (x : Request) : Info :=
  let j := x.1.1
  let N := j.1.2.2.1
  let k := j.1.2.2.2.1
  (N/k+1,(k:ℝ)/N,x.1.2.2,x.2)

def setup : Code ℝ info :=
  let N : Code ℝ (fun x : Request => x.1.1.1.2.2.1) := arg.fst.fst.fst.snd.snd.fst
  let k : Code ℝ (fun x : Request => x.1.1.1.2.2.2.1) := arg.fst.fst.fst.snd.snd.snd.fst
  ((N.binary k .divI).binary (atom .oneI) .plusI).pair
    (((k.seq toWeight).binary (N.seq toWeight) (.quotient (div_zero (G₀ := ℝ)))).pair (arg.fst.snd.snd.pair arg.snd))

def count : Code ℝ (fun x : Piece =>
    let d := x.1.1
    Robust.copies (Robust.slope (x.2.2/d.2.2.1) d.2.2.2 * d.2.2.2) d.2.1 d.1) :=
  let t : Code ℝ (fun x : Piece => x.1.1.2.2.2) := arg.fst.fst.snd.snd.snd
  (((((arg.snd.snd.binary arg.fst.fst.snd.snd.fst (.quotient (div_zero (G₀ := ℝ)))).pair t).seq
    Robust.P.slope).binary t .times).pair
      (arg.fst.fst.snd.fst.pair arg.fst.fst.fst)).seq Robust.P.copies

def batch : Code ℝ (fun x : Info × Arcs =>
    x.2.flatMap fun a =>
      List.replicate (Robust.copies (Robust.slope (a.2/x.1.2.2.1) x.1.2.2.2 * x.1.2.2.2)
        x.1.2.1 x.1.1) a.1) :=
  arg.snd.flatMap ((count.pair arg.snd.fst).seq replicate)

def graph : Code ℝ Protect.graph :=
  (setup.pair arg.fst.fst.snd.snd).seq batch

variable {F : UnitPrice} (p : Code ℝ F)
def invoke : Code ℝ (fun x : Request =>
    F (x.1.1.1.1,x.1.1.1.2.1,x.1.1.2.1,Protect.graph x)) :=
  (arg.fst.fst.fst.fst.pair (arg.fst.fst.fst.snd.fst.pair
    (arg.fst.fst.snd.fst.pair graph))).seq p

def quoteAt : Code ℝ (Protect.quoteAt F) :=
  (arg.fst.fst.fst.fst.pair (arg.fst.snd.fst.pair
    (arg.fst.fst.snd.fst.pair (invoke p)))).seq Compress.P.trim

theorem setup_time (x : Request) :
    setup.time x ≤ 14*x.1.1.1.2.2.1+14*x.1.1.1.2.2.2.1+112 := by
  have := toWeight_time (W := ℝ) x.1.1.1.2.2.1
  have := toWeight_time (W := ℝ) x.1.1.1.2.2.2.1
  unfold setup; scalar_time; omega

theorem count_time (x : Piece) : count.time x ≤ 53*x.1.1.1+130 := by
  have := Robust.P.slope_time (x.2.2/x.1.1.2.2.1) x.1.1.2.2.2
  have := Robust.P.copies_time (Robust.slope (x.2.2/x.1.1.2.2.1) x.1.1.2.2.2 * x.1.1.2.2.2)
    x.1.1.2.1 x.1.1.1
  unfold count; scalar_time; omega

theorem copies_le (a ν : ℝ) (m : ℕ) : Robust.copies a ν m ≤ m := by
  suffices ∀ z : ℕ × ℝ, ((more a ν)^[m] z).1 ≤ m+z.1 from this (0,0)
  intro z
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    apply (ih _).trans
    unfold more; split <;> omega

theorem batch_time (i : Info) (E : Arcs) :
    batch.time (i,E) ≤ (109*i.1+202)*E.length+9 := by
  unfold batch
  apply le_trans (flatMap_le _ _ _ (71*i.1+152) i.1 ?_)
  · scalar_time; rw [show 50+(71*i.1+152)+38*i.1 = 109*i.1+202 by omega]; omega
  · intro a _
    rw [List.length_replicate]
    refine ⟨?_,copies_le _ _ _⟩
    have := count_time ((i,E),a)
    rw [time_seq,time_pair]
    apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (replicate_time _ _) _) _)
    have := copies_le (Robust.slope (a.2/i.2.2.1) i.2.2.2 * i.2.2.2) i.2.1 i.1
    scalar_time
    dsimp only at *
    omega

variable {ι : Type} [DecidableEq ι] {G : Net ι ℕ} {l : List ι} {vs : VS} {n L N k A C : ℕ}
  {T t : ℝ}

theorem le_size (N k : ℕ) : N ≤ size N k := by rw [size,Nat.mul_add,Nat.mul_one]; omega

theorem graph_time (h : Data G l vs n L N k) (key : ι → ℕ) (θ T t : ℝ) :
    graph.time ((job G l vs key n L N k A,θ,T),t) ≤ 350*(size N k+1) := by
  let x := ((job G l vs key n L N k A,θ,T),t)
  have hs := setup_time x
  have hb := batch_time (info x) (l.map (encode G key))
  rw [List.length_map] at hb
  have hc := h.cover
  have hk := h.small
  have := Nat.mul_le_mul_right (N/k) (show l.length ≤ N by omega)
  unfold graph; scalar_time
  dsimp only [info,x,job] at hs hb ⊢
  unfold size
  ring_nf at *; omega

variable {p}

theorem quote_time (h : Data G l vs n L N k) (key : ι → ℕ) (θ : ℝ)
    (hu : UnitBound p n L A C) (hT : 0 < T) (ht : 0 < t) :
    (quoteAt p).time ((job G l vs key n L N k A,θ,T),t) ≤
      1250*(n+C+1)*(size N k+1) := by
  let y := multiply N k T t (l.map (encode G key))
  have hs := h.mult_size key hT ht
  have hv : vs.length ≤ N := by have := h.cover; omega
  have hw := (hu.spec vs y h.different h.fields (h.mult_inside key T t)
    ((Nat.add_le_add hv hs).trans h.atMost)).2
  have hb := graph_time (A := A) h key θ T t
  have hq := Compress.P.trim_time n θ vs (F (n,L,vs,y)) h.field_len
  have hi := hv.trans (le_size N k)
  have ht₁ := Nat.mul_le_mul_left C (show vs.length+y.length+1 ≤ 2*size N k+1 by unfold y; omega)
  have ht₂ := Nat.mul_le_mul_left n hi
  unfold quoteAt invoke
  scalar_time
  dsimp only [job,Protect.graph] at hb ⊢
  unfold y at *
  ring_nf at *
  omega

end
end WM.Protect.P
