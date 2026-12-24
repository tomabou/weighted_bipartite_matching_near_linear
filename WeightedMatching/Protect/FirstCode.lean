import WeightedMatching.Protect.First

namespace WM.Protect.P
open Scale Robust Lift Expansion Machine Machine.Code Trie Tree
noncomputable section

abbrev Entry := (ℕ × Trie.T ℝ) × Arc ℝ

def diff : Code ℝ (fun x : Entry => Protect.diff x.1.1 x.1.2 x.2) :=
  ((arg.fst.fst.pair (arg.fst.snd.pair arg.snd.fst.snd.fst)).seq Trie.P.price).binary
    ((arg.fst.fst.pair (arg.fst.snd.pair arg.snd.fst.snd.snd.fst)).seq Trie.P.price) .minus

def tag : Code ℝ (fun x : Entry => Protect.tag x.1.1 x.1.2 x.2) :=
  (arg.snd.fst.snd.snd.snd.binary diff .minus).pair arg.snd

def larger : Code ℝ (fun x : Label × Label => Protect.larger x.1 x.2) :=
  (arg.snd.fst.seq absW).binary (arg.fst.fst.seq absW) .le

def prep : Code ℝ (fun x : Job × Trie.T ℝ => Protect.prep x.1 x.2) :=
  (arg.fst.fst.fst.pair (arg.fst.snd.snd.map
    (((arg.fst.fst.fst.fst.pair arg.fst.snd).pair arg.snd).seq tag))).seq (Sorting.program larger)

def takeCount : Code ℝ Protect.takeCount :=
  arg.fst.snd.snd.snd.snd.binary
    (arg.fst.snd.snd.snd.fst.binary (atom .oneI) .plusI) .mulI

variable {F : UnitPrice} (p : Code ℝ F)

def primary : Code ℝ (fun x : Job => F (x.1.1,x.1.2.1,x.2.1,x.2.2.map Prod.fst)) :=
  (arg.fst.fst.pair (arg.fst.snd.fst.pair
    (arg.snd.fst.pair (arg.snd.snd.map arg.snd.fst)))).seq p

def firstPass : Code ℝ (Protect.firstPass F) :=
  (primary p).extend (arg.snd.pair (((arg.fst.seq takeCount).pair prep).seq splitAt))

def theta : Code ℝ Protect.theta :=
  caseOpt (arg.unary .head?) (atom .zero) (arg.snd.fst.seq absW)

theorem diff_time (n : ℕ) (q : Trie.T ℝ) (a : Arc ℝ) :
    diff.time ((n,q),a) ≤ 302*n+142 := by
  have := Trie.P.price_time n q a.1.2.1
  have := Trie.P.price_time n q a.1.2.2.1
  unfold diff; scalar_time; omega

theorem tag_time (n : ℕ) (q : Trie.T ℝ) (a : Arc ℝ) :
    tag.time ((n,q),a) ≤ 302*n+160 := by
  have := diff_time n q a
  unfold tag; scalar_time; omega

theorem larger_time (x : Label × Label) : larger.time x ≤ 37 := by
  have := absW_time x.1.1
  have := absW_time x.2.1
  unfold larger; scalar_time; omega

theorem theta_time (l : Labels) : theta.time l ≤ 24 := by
  unfold theta; scalar_time
  cases l.head? with
  | none => exact by decide
  | some a => have := absW_time a.1; simp only [Option.elim_some]; omega

theorem prep_time (x : Job) (q : Trie.T ℝ) :
    prep.time (x,q) ≤ 800*(x.1.1+1)*(x.2.2.length+1) := by
  unfold prep
  rw [time_seq,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left (map_le _ _ _ (302*x.1.1+184) ?_) _) _)
    (Sorting.time _ larger_time _ _)) _)
  · rw [List.length_map]; scalar_time; ring_nf; omega
  · intro a _
    have := tag_time x.1.1 q a
    scalar_time; omega

theorem takeCount_time (x : Job) : takeCount.time x ≤ 29 := by
  unfold takeCount; scalar_time; omega

variable {ι : Type} [DecidableEq ι] {G : Net ι ℕ} {l : List ι} {vs : VS} {n L N k A C : ℕ}
  {p}

theorem primary_time (h : Data G l vs n L N k) (key : ι → ℕ) (hu : UnitBound p n L A C) :
    (primary p).time (job G l vs key n L N k A) ≤ (C+90)*(N+1) := by
  have hv : vs.length+(l.map (record G key)).length ≤ N := by
    rw [List.length_map]; exact h.cover
  have ht := (hu.spec vs _ h.different h.fields (h.inside key)
    (hv.trans (by have := h.atMost; omega))).2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hv 1))
  rw [List.length_map] at hv
  unfold primary
  rw [time_seq]
  simp only [job,List.map_map]
  change p.time (n,L,vs,l.map (Prod.fst ∘ encode G key)) ≤ C*(N+1) at ht
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left ht _) _)
  scalar_time
  have hx := map_le (W := ℝ) (l := fun x : Job => x.2.2)
    arg.snd.snd (b := fun x => x.2.1) arg.snd.fst (job G l vs key n L N k A) 5
    (by intros; scalar_time; omega)
  simp only [arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps,job,List.length_map] at hx ⊢
  ring_nf; omega

theorem firstPass_time (h : Data G l vs n L N k) (key : ι → ℕ) (hu : UnitBound p n L A C) :
    (firstPass p).time (job G l vs key n L N k A) ≤ 1100*(n+C+1)*(N+1) := by
  let x := job G l vs key n L N k A
  let q := F (x.1.1,x.1.2.1,x.2.1,x.2.2.map Prod.fst)
  have hp := primary_time h key hu
  have ht := takeCount_time x
  have hd := prep_time x q
  have hs := splitAt_time (W := ℝ) (Protect.takeCount x) (Protect.prep x q)
  have hv : x.2.2.length ≤ 2^n := by
    dsimp only [x,job]; rw [List.length_map]; have := h.edge_len; omega
  have he := (Sorting.spec Protect.larger compare_larger
    (show (x.2.2.map (Protect.tag x.1.1 q)).length ≤ 2^x.1.1 by rw [List.length_map]; exact hv)).1.length_eq
  change (Protect.prep x q).length = _ at he
  rw [he,List.length_map] at hs
  have hl : l.length ≤ N := by have := h.cover; omega
  have := Nat.mul_le_mul_left n hl
  unfold firstPass
  scalar_time
  simp only [q,x,job,List.length_map] at ht hd hs hp ⊢
  ring_nf at hd hp hs ⊢
  omega

end
end WM.Protect.P
