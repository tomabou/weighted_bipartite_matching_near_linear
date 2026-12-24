import WeightedMatching.Robust.Chain

/-! The first set of exceptions and the input to the threshold trials.
The guarantee must also hold when removing k edges permits exact fitting. -/
namespace WM.Robust
open Scale Lift Expansion
noncomputable section

variable {ι V : Type} [DecidableEq ι]

def cost (G : Net ι V) (D : Finset ι) (x : Vec V) := norm (G.E \ D) G.w (G.res x)
def unit (G : Net ι V) : Net ι V := {G with w := fun _ => 1}
def rest (G : Net ι V) (D : Finset ι) (x : Vec V) : Net ι V :=
  {G with E := G.E \ D, c := G.res x}

structure First (G : Net ι V) (k A : ℕ) (p : Vec V) (F : Finset ι) (θ : ℝ) : Prop where
  approx : approximation (unit G) A p
  inside : F ⊆ G.E
  small : F.card ≤ A*(k+1)
  nonneg : 0 ≤ θ
  bound : ∀ e ∈ G.E \ F, |G.res p e| ≤ θ
  large : 0 < θ → F.card = A*(k+1) ∧ ∀ e ∈ F, θ ≤ |G.res p e|

variable {G : Net ι V} {k A L : ℕ} {D F : Finset ι} {p x : Vec V} {θ M : ℝ}

theorem cost_nn (h : G.pos) (D : Finset ι) (x : Vec V) : 0 ≤ cost G D x :=
  norm_nonneg (fun _ he => (h _ (Finset.mem_sdiff.mp he).1).le) _

theorem res_rest (G : Net ι V) (F : Finset ι) (p y : Vec V) (e : ι) :
    (rest G F p).res y e = G.res (p+y) e := by
  simp only [Net.res,rest,Tree.Ends.B,Pi.add_apply]; ring

structure Size (G : Net ι V) (M : ℝ) (k : ℕ) : Prop where
  one : 1 ≤ M
  budget : 0 < k
  spare : (k:ℝ) ≤ M^2
  card : (G.E.card:ℝ) ≤ M^2
  lower : ∀ e ∈ G.E, 1/M^5 ≤ G.w e
  upper : ∀ e ∈ G.E, G.w e ≤ M^3

omit [DecidableEq ι] in
theorem Size.pos (b : Size G M k) : G.pos := by
  have hm : 0 < M := by linarith [b.one]
  exact fun _ he => lt_of_lt_of_le (by positivity) (b.lower _ he)

theorem unit_cost (b : Size G M k) (hd : D ⊆ G.E) (hk : D.card ≤ k)
    (ht : 0 ≤ θ) (x : Vec V) :
    err (unit G) θ x ≤ k*θ + M^5*cost G D x := by
  have hm : 0 < M := by linarith [b.one]
  change (∑ e ∈ G.E, (1:ℝ)*rho θ (G.res x e)) ≤ _
  rw [← Finset.sum_sdiff hd,add_comm]
  apply add_le_add
  · apply (Finset.sum_le_card_nsmul _ _ θ (fun _ _ => by rw [one_mul]; exact min_le_left _ _)).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) ht
  · rw [cost,norm,Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have hw := (div_le_iff₀ (by positivity : 0 < M^5)).mp (b.lower e (Finset.mem_sdiff.mp he).1)
    rw [one_mul,← mul_assoc,mul_comm (M^5)]
    exact (min_le_right _ _).trans (le_mul_of_one_le_left (abs_nonneg _) hw)

theorem First.theta (h : First G k A p F θ) (ha : 0 < A) (b : Size G M k)
    (hd : D ⊆ G.E) (hk : D.card ≤ k) (x : Vec V) :
    θ ≤ M^5 * cost G D x := by
  have hm : 0 < M := by linarith [b.one]
  rcases h.nonneg.eq_or_lt with h0|ht
  · rw [← h0]
    exact mul_nonneg (by positivity) (cost_nn b.pos _ _)
  obtain ⟨hf,hh⟩ := h.large ht
  have h₁ : (F.card:ℝ)*θ ≤ err (unit G) θ p := by
    change _ ≤ ∑ e ∈ G.E, (1:ℝ)*rho θ (G.res p e)
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg h.inside
      (fun _ _ _ => mul_nonneg zero_le_one (rho_nonneg ht.le _)))
    exact Finset.sum_le_sum fun _ he => by rw [one_mul,rho,min_eq_left (hh _ he)]
  have h₂ := h₁.trans ((h.approx x θ ht).trans (mul_le_mul_of_nonneg_left
    (unit_cost b hd hk ht.le x) (by positivity : (0:ℝ) ≤ A)))
  rw [hf] at h₂
  push_cast at h₂
  exact le_of_mul_le_mul_left (by linarith only [h₂]) (by positivity : (0:ℝ) < A)

theorem First.cost (h : First G k A p F θ) (b : Size G M k) :
    Robust.cost G F p ≤ M^5 * θ := by
  have hm : 0 < M := by linarith [b.one]
  have ht := h.nonneg
  have h₁ : ((G.E \ F).card:ℝ) ≤ M^2 :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans b.card
  apply (Finset.sum_le_card_nsmul _ _ (M^3 * θ) (fun e he => ?_)).trans
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ M^3*θ)).trans_eq (by ring)
  · exact mul_le_mul (b.upper _ (Finset.mem_sdiff.mp he).1) (h.bound _ he)
      (abs_nonneg _) (by positivity)

end
end WM.Robust
