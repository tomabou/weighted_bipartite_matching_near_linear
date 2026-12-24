import WeightedMatching.Lift.Matrix

/-! Lifting the price from the child and extending a competitor in the
reverse direction. The fixed charge retains deleted ordinary edges. -/
namespace WM.Lift.Diagram
open Scale Tree
noncomputable section

def loss (χ A k : ℝ) := A + 3*χ + k*(1+2*χ*(1+A))

variable {ι V U : Type} {T : Diagram ι V U} {χ A : ℝ}

theorem child_tv (T : Diagram ι V U) (q : Vec U) : T.child.tv q =
    norm T.tree T.t (T.diff q) + norm T.F T.G.w (T.G.D.B (T.down q)) := by
  rw [Net.tv,norm,show T.child.E = T.tree.disjSum T.F from rfl,Finset.sum_disjSum]
  rfl

theorem child_res (T : Diagram ι V U) (q : Vec U) : T.child.R q =
    norm T.tree T.t (T.diff q) + norm T.F T.G.w (T.G.res (T.base + T.down q)) := by
  rw [Net.R,norm,show T.child.E = T.tree.disjSum T.F from rfl,Finset.sum_disjSum]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    change T.t i * |(0:ℝ) - T.diff q i| = _
    rw [zero_sub,abs_neg]
  · apply Finset.sum_congr rfl
    intro e _
    change T.G.w e * |T.G.res T.base e - T.G.D.B (T.down q) e| = _
    congr 2
    simp only [Net.res,Ends.B,Pi.add_apply]
    ring

namespace Valid

variable (h : T.Valid χ A)
include h

theorem tree_cap (x : Vec U) : norm T.tree T.t x ≤ 2 * norm T.nodes T.a x := by
  unfold norm
  rw [Finset.mul_sum]
  apply le_trans (b := ∑ i ∈ T.nodes, T.t i * |x i|)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ hi _ => mul_nonneg (h.tn _ hi) (abs_nonneg _))
  · exact Finset.sum_le_sum fun i hi => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.tight i hi) (abs_nonneg _)

theorem local_cap (x : Vec U) : norm T.nodes T.J x ≤ 3 * norm T.nodes T.a x := by
  unfold norm
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (show T.J i ≤ 3*T.a i by
      unfold J
      linarith only [h.tight i hi]) (abs_nonneg _)

theorem extend_tv (z : Vec V) : ∃ q, T.Agree (T.down q) z ∧
    norm T.nodes T.J (T.diff q) ≤ 3 * χ * T.G.tv z ∧
    T.child.tv q ≤ (1 + 2 * χ) * T.G.tv z := by
  obtain ⟨q,hq,ht⟩ := h.extend z
  have hh : norm T.nodes T.a (T.diff q) ≤ χ * T.G.tv z :=
    ht.trans (mul_le_mul_of_nonneg_left (h.hle _) h.treeLoss)
  refine ⟨q,hq,?_,?_⟩
  · rw [mul_assoc]
    exact (h.local_cap _).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  · have eq : norm T.F T.G.w (T.G.D.B (T.down q))=norm T.F T.G.w (T.G.D.B z) :=
      Finset.sum_congr rfl fun e he => by rw [hq e (h.Fsub he)]
    rw [child_tv,eq,add_mul,one_mul,mul_assoc,add_comm (T.G.tv z)]
    exact add_le_add ((h.tree_cap _).trans (mul_le_mul_of_nonneg_left hh (by norm_num))) (h.fle _)

theorem shift (p : Vec V) : norm T.H T.G.w (T.G.D.B (p - T.base)) ≤ (1+A) * T.G.R p := by
  have he : T.G.D.B (p - T.base) = fun e => T.G.res T.base e - T.G.res p e := by
    funext e
    simp only [Net.res,Ends.B,Pi.sub_apply]
    ring
  rw [he,add_mul,one_mul,add_comm (T.G.R p)]
  exact (norm_sub h.nonneg _ _).trans (add_le_add (h.old.trans (h.robust _)) (h.hle _))

theorem extend_price (p : Vec V) :
    ∃ q, T.child.R q ≤ (1+2*χ*(1+A))*T.G.R p := by
  obtain ⟨q,hq,ht⟩ := h.extend (p - T.base)
  have h0 := ht.trans (mul_le_mul_of_nonneg_left (h.shift _) h.treeLoss)
  have h1 := (h.tree_cap _).trans (mul_le_mul_of_nonneg_left h0 (by norm_num))
  refine ⟨q,?_⟩
  have eq : norm T.F T.G.w (T.G.res (T.base+T.down q))=norm T.F T.G.w (T.G.res p) := by
    refine Finset.sum_congr rfl fun e he => ?_
    have hh := hq e (h.Fsub he)
    simp only [Net.res,Ends.B,Pi.add_apply,Pi.sub_apply] at hh ⊢
    congr 3
    linarith
  rw [child_res,eq,add_mul,one_mul,add_comm (T.G.R p)]
  rw [← mul_assoc,← mul_assoc] at h1
  exact add_le_add h1 (h.fle _)

theorem price {q : Vec U} {r k : ℝ} (hk : 0 ≤ k) (hp : T.child.Price k q r) :
    T.G.Price (loss χ A k) (T.liftPrice q) (T.fixed + r) := by
  classical
  refine ⟨(h.lift_res _).trans (add_le_add le_rfl hp.upper),fun p => ?_⟩
  obtain ⟨z,hz⟩ := h.extend_price p
  have hr := (hp.approx z).trans (mul_le_mul_of_nonneg_left hz hk)
  rw [loss,add_mul,add_mul,mul_assoc k]
  apply add_le_add _ hr
  exact (h.robust _).trans (le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num) h.treeLoss) (h.pos.R p)))

end Valid
end
end WM.Lift.Diagram
