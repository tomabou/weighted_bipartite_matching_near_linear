import WeightedMatching.Robust.Approximation

/-! Composing the rounds of the common-shift construction. Each raw
candidate may be deterministically compressed if this decreases the
normalized loss. -/
namespace WM.Robust
open Scale Lift Expansion
noncomputable section

variable {ι V : Type}

def Common (G : Net ι V) (u : Vec ι) (A k t : ℝ) (p : Vec V) :=
  ∀ y, U G u t p ≤ A * (finishCost G u y + k)

theorem compressed {G : Net ι V} {u : Vec ι} {A k t : ℝ} {p q : Vec V}
    (h : Common G u A k t p) (ht : 0 < t) (hu : ∀ e ∈ G.E, 0 ≤ u e)
    (hc : ∀ e ∈ G.E, |G.res q e| ≤ |G.res p e|) : Common G u A k t q := by
  intro y
  exact le_trans (Finset.sum_le_sum fun e he =>
    mul_le_mul_of_nonneg_left (min_le_min le_rfl (hc _ he)) (slope_nn (hu _ he) ht)) (h y)

inductive Chain (G : Net ι V) (u : Vec ι) (A k : ℝ) : ℕ → ℝ → Vec V → Prop
  | start {t p} : 0 < t → (∀ e ∈ G.E, 1/t ≤ u e) → Common G u A k t p →
      Chain G u A k 0 t p
  | next {j t p f q} : Chain G u A k j (2*t) p → Common G u A k t f →
      stage G u t q ≤ stage G u (2*t) p + 2 * U G u t f → Chain G u A k (j+1) t q

variable {G : Net ι V} {u : Vec ι} {A k t : ℝ} {j : ℕ} {p f q : Vec V}

theorem Chain.bound (h : Chain G u A k j t p) (y : Vec V) :
    stage G u t p ≤ (1+2*j) * A * (finishCost G u y + k) := by
  induction h with
  | start ht hi hc =>
    rw [stage_first G ht hi,Nat.cast_zero,mul_zero,add_zero,one_mul]
    exact hc y
  | next _ hf hu ih =>
    apply hu.trans
    apply (add_le_add ih (mul_le_mul_of_nonneg_left (hf y) (by norm_num : (0:ℝ) ≤ 2))).trans_eq
    push_cast; ring

theorem Chain.finish (h : Chain G u A k j t p) (he : ∀ e ∈ G.E, u e ≤ 1/t) (y : Vec V) :
    finishCost G u p ≤ (1+2*j) * A * (finishCost G u y + k) := by
  rw [← stage_last G he p]
  exact h.bound y

theorem Chain.choose {X : Finset V} {z : Vec V}
    (h : Chain G u A k j (2*t) p) (hf : Common G u A k t f)
    (hz : Grid X (2*t) p f z) (hc : Closed G X) (hu : ∀ e ∈ G.E, 0 ≤ u e)
    (hmin : ∀ ξ ∈ changes X (2*t) p f z,
      stage G u t q ≤ stage G u t (rounded (2*t) p f z ξ)) : Chain G u A k (j+1) t q := by
  obtain ⟨ξ,hξ,he⟩ := common_shift hz hc hu
  exact .next h hf ((hmin _ hξ).trans he)

end
end WM.Robust
