import WeightedMatching.Layer.Energy

namespace WM.Layer
open Route.Refine Route.Cut Finset
open Route.Repair (ratio)
noncomputable section

def allot (G : Model) (N P C : ℕ) :=
  (G.a.b+1)*(24*G.a.θ*N+12*P+16*G.a.θ*C)
def rate (G : Model) := 100*(G.a.b+1)*G.a.θ
def used (G : Model) (H : SetE) (r : Owners) (d : ℕ) := mass (active H r) G.copies + d
def small (G : Model) (N : ℕ) (H : SetE) (r : Owners) (d : ℕ) :=
  used G H r d ≤ 2*G.a.θ*N

structure Budget (G : Model) (N : ℕ) : Prop where
  cover : G.X.card+G.E.card ≤ N
  positive : 0<N
  room : 2*(rate G*N)<2^G.a.b
  spread : 256*G.a.b*(G.a.b+1)*G.a.θ ≤ ratio G.a.p

/-- d and f are the numbers of copies already deleted on entry to
this layer and on its boundary. w is the accumulated edit work. -/
structure Account (G : Model) (N : ℕ) (H : SetE) (r s : Owners) (d f w : ℕ) (x : State) : Prop where
  rep : Rep G H r s x
  sub : H ⊆ G.E
  input : small G N H r d
  saved : w+lock G H r (s ∘ r) ≤ allot G N (used G H r d) (used G H (s ∘ r) f)
  volume : G.totalMass x ≤ w+2*G.a.θ*used G H (s ∘ r) f
  splits : ratio G.a.p*used G H (s ∘ r) f+G.potential x ≤ 2*G.a.b*w

variable {G : Model} {H U : SetE} {r q s t : Owners} {b : Notice} {e : Arc}
  {N P C c k d f w : ℕ} {x : State}

theorem bpos (G : Model) : 0<G.a.b := (by decide : 0<2).trans_le G.a.ok.game.log
theorem rate_pos (G : Model) : 0<rate G := by
  have := G.a.ok.factor; unfold rate; positivity

theorem Budget.space (h : Budget G N) : G.X.card ≤ 2^G.a.b := by
  have hh := h.room; have := h.cover
  have := Nat.le_mul_of_pos_left N (rate_pos G); omega

theorem allot_mono (hp : P ≤ 2*G.a.θ*N) :
    allot G N P C ≤ (G.a.b+1)*G.a.θ*(48*N+16*C) := by
  apply le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hp) _) _))
  apply le_of_eq; ring

theorem allot_limit (hp : P ≤ 2*G.a.θ*N) (hc : C ≤ N) :
    allot G N P C + 2*G.a.θ*C ≤ rate G*N := by
  apply le_trans (Nat.add_le_add (allot_mono hp |>.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)))
      (Nat.mul_le_mul_left _ hc))
  unfold rate; ring_nf; omega

theorem Budget.close (h : Budget G N) (hp : P ≤ 2*G.a.θ*N)
    (hw : w ≤ allot G N P C) (hs : ratio G.a.p*C ≤ 2*G.a.b*w) : C ≤ N := by
  have hh := (Nat.mul_le_mul_right C h.spread).trans (hs.trans (Nat.mul_le_mul_left _ (hw.trans (allot_mono hp))))
  have hb := bpos G
  have ht := G.a.ok.factor
  refine Nat.le_of_mul_le_mul_left ?_ (show 0<G.a.b*(G.a.b+1)*G.a.θ by positivity)
  have hw := Nat.mul_le_mul_left (G.a.b*(G.a.b+1)*G.a.θ) (Nat.zero_le N)
  ring_nf at hh hw ⊢; omega

namespace Account
variable (a : Account G N H r s d f w x) (h : Budget G N)
include h a
theorem output : used G H (s ∘ r) f ≤ N :=
  h.close a.input ((Nat.le_add_right _ _).trans a.saved) ((Nat.le_add_right _ _).trans a.splits)
theorem work : w ≤ rate G*N := by
  have := allot_limit a.input (a.output h)
  have := a.saved; omega
theorem room {P' : ℕ} (hh : w+k ≤ allot G N P' (used G H (s ∘ r) f))
    (hp : P' ≤ 2*G.a.θ*N) : Space G x k := by
  have := allot_limit hp (a.output h)
  have := a.volume
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) h.room
end Account

end
end WM.Layer
