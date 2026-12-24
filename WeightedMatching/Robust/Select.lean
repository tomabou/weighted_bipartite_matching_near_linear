import WeightedMatching.Robust.First

/-! Convert a bound on clipped loss to an ordinary residual bound
and a bound on the number of exceptions. -/
namespace WM.Robust
open Scale Lift Expansion
noncomputable section
variable {ι V : Type} [DecidableEq ι]

def scaled (G : Net ι V) (T : ℝ) : Vec ι := fun e => G.w e / T
def saturated (G : Net ι V) (T : ℝ) (q : Vec V) :=
  G.E.filter fun e => 1 ≤ scaled G T e * |G.res q e|

variable {G : Net ι V} {D F : Finset ι} {p x q : Vec V} {T : ℝ} {k : ℕ}

omit [DecidableEq ι] in
theorem clipped_abs (G : Net ι V) (T : ℝ) (x : Vec V) (e : ι) :
    clipped (scaled G T e) (G.res x e) ≤ G.w e * |G.res x e| / T := by
  rw [clipped,scaled,div_mul_eq_mul_div]
  exact min_le_right _ _

theorem trial_upper (h : G.pos) (ht : 0 < T) (hk : D.card ≤ k)
    (hb : cost G D x ≤ k*T) (F : Finset ι) (p : Vec V) :
    finishCost (rest G F p) (scaled G T) (x-p) ≤ 2*(k:ℝ) := by
  let r := fun e => clipped (scaled G T e) (G.res x e)
  have he : finishCost (rest G F p) (scaled G T) (x-p) = ∑ e ∈ G.E \ F, r e :=
    Finset.sum_congr rfl fun e _ => by rw [res_rest,add_sub_cancel]
  rw [he,two_mul]
  have h₁ : ∑ e ∈ G.E \ F, r e ≤ ∑ e ∈ G.E, r e :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun e he _ =>
      clipped_nn (div_nonneg (h _ he).le ht.le) _
  apply h₁.trans
  rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := G.E) (s₂ := D))]
  apply add_le_add
  · apply le_trans _ ((div_le_iff₀ ht).mpr hb)
    rw [cost,norm,div_eq_mul_inv,Finset.sum_mul]
    have hh : G.E \ (G.E ∩ D) = G.E \ D := by ext; simp
    rw [hh]
    exact Finset.sum_le_sum fun e _ => by rw [← div_eq_mul_inv]; exact clipped_abs G T x e
  · apply (Finset.sum_le_card_nsmul _ _ 1 (fun _ _ => min_le_left _ _)).trans
    rw [nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_right).trans hk)

omit [DecidableEq ι] in
theorem sat_card (h : G.pos) (ht : 0 < T) (q : Vec V) :
    ((saturated G T q).card : ℝ) ≤ finishCost G (scaled G T) q := by
  rw [← mul_one ((saturated G T q).card:ℝ),← nsmul_eq_mul,← Finset.sum_const]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (show saturated G T q ⊆ G.E from Finset.filter_subset _ _)
    (fun e he _ => clipped_nn (div_nonneg (h _ he).le ht.le) (G.res q e)))
  exact Finset.sum_le_sum fun _ he => le_min le_rfl (Finset.mem_filter.mp he).2

theorem sat_cost (h : G.pos) (ht : 0 < T) (q : Vec V) :
    cost G (saturated G T q) q ≤ T * finishCost G (scaled G T) q := by
  rw [finishCost,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (t := saturated G T q))
    (fun e he _ => mul_nonneg ht.le (clipped_nn (div_nonneg (h _ he).le ht.le) _)))
  refine Finset.sum_le_sum fun e he => ?_
  have hn := (Finset.mem_sdiff.mp he).2
  have hl : scaled G T e * |G.res q e| ≤ 1 :=
    le_of_not_ge fun hh => hn <| Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1,hh⟩
  rw [clipped,min_eq_right hl,scaled,← mul_assoc,mul_div_cancel₀ _ ht.ne']

theorem sat_rest (h : G.pos) (ht : 0 < T) (p q : Vec V) (F : Finset ι) :
    cost G (F ∪ saturated (rest G F p) T q) (p+q) ≤
      T * finishCost (rest G F p) (scaled G T) q := by
  have hg : (rest G F p).pos := fun _ he => h _ (Finset.mem_sdiff.mp he).1
  apply le_trans _ (sat_cost hg ht q)
  unfold cost norm
  apply le_of_eq
  refine Finset.sum_congr ?_ fun e _ => ?_
  · simp only [rest]
    ext; simp; tauto
  · rw [res_rest]; rfl

end
end WM.Robust
