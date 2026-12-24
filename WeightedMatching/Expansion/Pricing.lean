import WeightedMatching.Expansion.Clip

/-!
# Pricing on one expanding part (§7.1)

The median may depend on the competitor. Neither it nor the prices that
minimize the full residual need to vary with the clipping threshold. -/
namespace WM.Expansion
open Scale Lift
noncomputable section

variable {ι V : Type}

def errors (E : Finset ι) (w : Vec ι) (t : ℝ) (x : Vec ι) :=
  ∑ e ∈ E, w e * rho t (x e)

def err (G : Net ι V) (t : ℝ) (x : Vec V) := errors G.E G.w t (G.res x)

def centers (X : Finset V) (μ : Vec V) (t : ℝ) (p x : Vec V) (m : ℝ) :=
  errors X μ t fun v => p v - x v - m

def Optimal (G : Net ι V) (p : Vec V) := ∀ x, G.R p ≤ G.R x

variable {G : Net ι V} {p x : Vec V} {X : Finset V} {μ : Vec V} {t m σ : ℝ}

theorem clipped_change (G : Net ι V) (p x : Vec V) (m : ℝ) (ht : 0 ≤ t) (e : ι) :
    let v := fun i => clip t (p i - x i - m)
    |G.D.B v e| ≤ (|G.res p e| - |G.res (p-v) e|) + 4*rho t (G.res x e) := by
  let v := fun i => clip t (p i - x i - m)
  let f := fun i => p i - x i - m
  have hs := clip_segment t (f (G.D.tail e)) (f (G.D.head e))
  have hu : |G.D.B v e| ≤ 2*t := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (clip_bound ht _) (clip_bound ht _))
  have hp : G.res p e = G.res x e - (f (G.D.tail e) - f (G.D.head e)) := by
    simp only [Net.res,Tree.Ends.B,f]; ring
  have hq : G.res (p-v) e = G.res p e + G.D.B v e := by
    simp only [Net.res,Tree.Ends.B,Pi.sub_apply]; ring
  change |G.D.B v e| ≤ (|G.res p e| - |G.res (p-v) e|) + _
  rw [hq,hp]
  exact decrease hs hu _

theorem clipped_tv (hw : G.pos) (ho : Optimal G p) (x : Vec V) (m : ℝ) (ht : 0 ≤ t) :
    G.tv (fun i => clip t (p i - x i - m)) ≤ 4 * err G t x := by
  let v := fun i => clip t (p i - x i - m)
  have h : G.tv v ≤ G.R p - G.R (p-v) + 4*err G t x := by
    unfold Net.tv Net.R norm err errors
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e he
    rw [← mul_sub,mul_left_comm 4 (G.w e),← mul_add]
    exact mul_le_mul_of_nonneg_left (clipped_change _ _ _ _ ht _) (hw _ he).le
  exact h.trans (add_le_of_nonpos_left (sub_nonpos.mpr (ho _)))

variable [DecidableEq V]

/-- Lemma D. The same center works simultaneously for all t. -/
theorem all_thresholds (hw : G.pos) (ho : Optimal G p) (hc : Closed G X)
    (he : Expands G X μ σ) (hp : ∀ v ∈ X, 0 ≤ μ v) (x : Vec V) :
    ∃ m, Median X μ (p-x) m ∧ ∀ t, 0 ≤ t → σ * centers X μ t p x m ≤ 4 * err G t x := by
  obtain ⟨m,hm⟩ := existence hp (p-x)
  refine ⟨m,hm,fun t ht => ?_⟩
  have hb := (deviation hc he hp (clip_median ht hp hm)).trans (clipped_tv hw ho x m ht)
  simpa only [Pi.sub_apply,centers,errors,norm,sub_zero,clip_abs ht] using hb

theorem centered_price (hw : G.pos) (ho : Optimal G p) (hc : Closed G X)
    (he : Expands G X μ σ) (hs : 0 < σ)
    (hp : ∀ v ∈ X, 0 ≤ μ v) (x : Vec V) :
    ∃ m, ∀ t, 0 ≤ t → centers X μ t p x m ≤ (4/σ) * err G t x := by
  obtain ⟨m,_,hm⟩ := all_thresholds hw ho hc he hp x
  exact ⟨m,fun t ht => by rw [div_mul_eq_mul_div,le_div_iff₀ hs,mul_comm]; exact hm t ht⟩

end
end WM.Expansion
