import WeightedMatching.Layer.Agree
import WeightedMatching.ScanTrace

/-! Replay split notifications, retaining chronological order on output. -/
namespace WM.Layer
open Route.Refine Route.Cut Finset Machine Machine.Code
noncomputable section
abbrev Request := Environment × Step × List Notice

def turn (a : Step) : Step := (a.1,a.2.reverse)
def attach (a y : Step) : Step := (y.1,y.2.reverse++a.2)
def follow (g d : ℕ) (u : Request × Step × Notice) : Step :=
  attach u.2.1 (splitOne g d ((u.1.1,u.2.1.1),u.2.2))
def consume (g d : ℕ) (u : Request) :=
  u.2.2.foldl (fun a b => follow g d (u,a,b)) (turn u.2.1)
def replay (g d : ℕ) (u : Request) := turn (consume g d u)

namespace P
def turn : Code ℝ Layer.turn := arg.fst.pair arg.snd.rev
def attach : Code ℝ (fun u : Step × Step => Layer.attach u.1 u.2) :=
  arg.snd.fst.pair (arg.snd.snd.rev.append arg.fst.snd)
def follow (g d : ℕ) : Code ℝ (Layer.follow g d) :=
  (arg.snd.fst.pair (((arg.fst.fst.pair arg.snd.fst.fst).pair arg.snd.snd).seq
    (splitOne g d))).seq attach
def consume (g d : ℕ) : Code ℝ (Layer.consume g d) :=
  arg.snd.snd.scan (arg.snd.fst.seq turn) (follow g d)
def replay (g d : ℕ) : Code ℝ (Layer.replay g d) := (consume g d).seq turn

theorem turn_time (a : Step) : turn.time a ≤ 19*a.2.length+12 := by
  have := (arg (Γ:=Step) (W:=ℝ)).snd.rev_le a
  unfold turn; simp only [arg,fst,snd,time_pair,time_seq,time_atom,WM.Machine.Op.steps] at *; omega
theorem attach_time (a y : Step) : attach.time (a,y) ≤ 57*y.2.length+30 := by
  let p := (arg (Γ:=Step × Step) (W:=ℝ))
  have := p.snd.snd.rev_le (a,y)
  have := p.snd.snd.rev.append_le p.fst.snd (a,y)
  simp only [attach,p,arg,fst,snd,time_pair,time_seq,time_atom,WM.Machine.Op.steps,List.length_reverse] at *; omega
theorem follow_time (g d : ℕ) (u : Request) (a : Step) (b : Notice) :
    let v := ((u.1,a.1),b)
    (follow g d).time (u,a,b) ≤ (splitOne g d).time v+
      57*(Layer.splitOne g d v).2.length+70 := by
  have := attach_time a (Layer.splitOne g d ((u.1,a.1),b))
  unfold follow; scalar_time; omega
end P

variable {G : Model} {H : SetE} {r q s v : Owners} {I : Index} {l : List Notice}
  {N d f w : ℕ} {a : Step}

theorem small.prior (h : small G N H q d) (hs : H ⊆ G.E) (he : refines G.X r q) :
    small G N H r d :=
  (Nat.add_le_add_right (mass_mono G.copies (active_finer he hs)) _).trans h

def Pending (G : Model) (N : ℕ) (H : SetE) (q v : Owners) (d f : ℕ) (a : Step)
    (r s : Owners) (w : ℕ) (l : List Notice) (u : Step) (j : ℕ) :=
  ∃ r' s' w', Trace G.X G.a.n r' l q ∧ Account G N H r' s' d f w' u.1 ∧
    Trace G.X G.a.n v u.2.reverse (s' ∘ r') ∧
    j+G.funds u.1+stamp G (s ∘ r) w+20*u.2.length ≤
      G.funds a.1+stamp G (s' ∘ r') w'+20*a.2.length

theorem follow_spec (h : Budget G N) (ht : Current G.toBase G.a.n H I) (hi : small G N H q d)
    (b : Notice) (z : List Notice) (u : Step) (j : ℕ)
    (ha : Pending G N H q v d f a r s w (b::z) u j) :
    let input := ((G.env I,a,l),u,b)
    Pending G N H q v d f a r s w z (follow G.a.g G.a.d input)
      (j+(P.follow G.a.g G.a.d).time input+6) := by
  obtain ⟨r',s',w',hh,hx,hy,hj⟩ := ha
  cases hh with
  | @cons _ q' _ _ _ hc hh =>
    obtain ⟨⟨t,hh',ho⟩,hk⟩ := split_step hx h hc (hi.prior ht.sub hh.finer) ht
    refine ⟨_,t,_,hh,hh',?_,?_⟩
    · simp only [follow,attach,List.reverse_append,List.reverse_reverse]
      exact hy.append ho
    · have := P.follow_time G.a.g G.a.d (G.env I,a,l) u b
      have := ho.size
      simp only [stamp,follow,attach,List.length_append,List.length_reverse] at *
      ring_nf at hk hj ⊢; omega

theorem replay_spec (h : Budget G N) (ht : Current G.toBase G.a.n H I)
    (ha : Account G N H r s d f w a.1) (he : Trace G.X G.a.n v a.2 (s ∘ r))
    (hi : small G N H q d) (hl : Trace G.X G.a.n r l q) :
    let input := (G.env I,a,l)
    let y := replay G.a.g G.a.d input
    ∃ t w', Account G N H q t d f w' y.1 ∧ Trace G.X G.a.n v y.2 (t ∘ q) ∧
      (P.replay G.a.g G.a.d).time input+G.funds y.1+stamp G (s ∘ r) w ≤
        G.funds a.1+stamp G (t ∘ q) w'+40*a.2.length+60 := by
  let input : Request := (G.env I,a,l)
  have hz : Pending G N H q v d f a r s w l (turn a) 0 :=
    ⟨_,_,_,hl,ha,by simpa [turn],by simp [turn]⟩
  obtain ⟨j,⟨p,t,k,hr,hx,hy,hj⟩,hk⟩ := scan_trace arg.snd.snd (arg.snd.fst.seq P.turn)
    (P.follow G.a.g G.a.d) input (Pending G N H q v d f a r s w) hz
    (fun b z _ u j hh => follow_spec h ht hi b z u j hh)
  cases hr with
  | nil hp =>
    have hs : ∀ i ∈ G.X, (t ∘ q) i=(t ∘ p) i := fun _ hv => congrArg t (hp _ hv)
    refine ⟨t,k,hx.agree hp,?_,?_⟩
    · simpa only [List.append_nil] using hy.append (.nil hs)
    · have hm := P.turn_time a
      have hb := P.turn_time (consume G.a.g G.a.d input)
      change j+G.funds (consume G.a.g G.a.d input).1+_+20*(consume G.a.g G.a.d input).2.length ≤ _ at hj
      change (P.consume G.a.g G.a.d).time input = _ at hk
      simp only [arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps] at hk
      rw [P.replay,time_seq]
      change (P.consume G.a.g G.a.d).time input + P.turn.time (consume G.a.g G.a.d input) + 1 +
        G.funds (consume G.a.g G.a.d input).1 + _ ≤ _
      rw [show stamp G (t ∘ q) k=stamp G (t ∘ p) k by rw [stamp,stamp,same_names hs]]
      dsimp only [input] at *; omega

end
end WM.Layer
