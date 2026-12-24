import WeightedMatching.Lift.Price

/-! The cut approximation uses every current column. A saved column
contributes its difference from the current one even when its stored
capacity is zero. -/
namespace WM.Lift.Diagram
open Scale Tree
noncomputable section

variable {ι V U : Type} {T : Diagram ι V U} {χ A : ℝ} {g : Vec V → ℝ}

namespace Valid
variable (h : T.Valid χ A)
include h

/-- Identity (25) at a leaf. -/
theorem split_leaf (q : Vec U) (v : V) : T.down q v =
    T.up q v + ∑ i ∈ T.nodes, T.diff q i * T.localDir i v := by
  rw [h.path]
  simp only [up,localDir,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  ring

theorem split_edge (q : Vec U) (e : ι) : T.G.D.B (T.down q) e =
    T.G.D.B (T.up q) e + ∑ i ∈ T.nodes, T.diff q i * T.G.D.B (T.localDir i) e := by
  simp only [Ends.B,h.split_leaf q,mul_sub,Finset.sum_sub_distrib]
  ring

theorem split_gain (hg : Represented T.G.D T.G.E g) (q : Vec U) : g (T.down q) =
    T.transpose g q + ∑ i ∈ T.nodes, T.diff q i * g (T.localDir i) := by
  obtain ⟨a,ha⟩ := hg
  simp only [transpose,ha,dot,h.split_edge q,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem local_bound (hg : Represented T.G.D T.G.E g) {j b : ℝ} (hj : 0 < j)
    (hb : 0 ≤ b) (hl : ∀ i ∈ T.nodes, 0 < T.J i → j * |g (T.localDir i)| ≤ b * T.J i)
    (x : Vec U) :
    j * |∑ i ∈ T.nodes, x i * g (T.localDir i)| ≤ b * norm T.nodes T.J x := by
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hj.le)
  rw [norm,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hp : 0 < T.J i
  · rw [abs_mul]
    exact (le_of_eq (show j*(|x i| * |g (T.localDir i)|) = j*|g (T.localDir i)| * |x i| by
      ring)).trans ((mul_le_mul_of_nonneg_right (hl i hi hp) (abs_nonneg _)).trans_eq (mul_assoc _ _ _))
  · have hz := Net.gain_zero h.pos hg ((h.local_tv hi).trans (le_of_not_gt hp))
    rw [hz,mul_zero,abs_zero,mul_zero]
    exact mul_nonneg hb (mul_nonneg (h.jn _ hi) (abs_nonneg _))

theorem cut {q : Vec U} {r k : ℝ} (hk : 0 ≤ k)
    (hg : Represented T.G.D T.G.E g) (hc : T.child.Cut (T.transpose g) k q r)
    {d : Vec V} {j : ℝ} (hj : 0 < j) (hb : 0 ≤ g d) (hv : T.G.tv d ≤ j)
    (hl : ∀ i ∈ T.nodes, 0 < T.J i → j * |g (T.localDir i)| ≤ g d * T.J i)
    (ht : j * T.transpose g q ≤ g d * r) :
    T.G.Cut g (loss χ A k) d j := by
  refine ⟨hj,hb,hv,fun z => ?_⟩
  obtain ⟨y,hy,hloc,htv⟩ := h.extend_tv z
  have hs := (h.local_bound hg hj hb hl (T.diff y)).trans (mul_le_mul_of_nonneg_left hloc hb)
  have ht' : j * |T.transpose g y| ≤ g d * (k * T.child.tv y) := by
    apply le_of_mul_le_mul_left _ hc.pos
    calc
      _ = j * (r * |T.transpose g y|) := by ring
      _ ≤ j * (k * T.transpose g q * T.child.tv y) :=
        mul_le_mul_of_nonneg_left (hc.approx y) hj.le
      _ = (j * T.transpose g q) * (k * T.child.tv y) := by ring
      _ ≤ (g d * r) * (k * T.child.tv y) :=
        mul_le_mul_of_nonneg_right ht (mul_nonneg hk (h.cp.tv y))
      _ = _ := by ring
  have hu := ht'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htv hk) hb)
  have he := h.split_gain hg y
  rw [hy.gain hg] at he
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hj.le)
  rw [mul_add]
  apply (add_le_add hu hs).trans
  have := h.treeLoss
  have := h.baseLoss
  have := h.pos.tv z
  unfold loss
  calc
    _ ≤ g d * (k * ((1 + 2 * χ) * T.G.tv z)) + g d * (3 * χ * T.G.tv z)
        + (A + 2*k*χ*A)*g d*T.G.tv z := le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

theorem oracle {k : ℝ} (hk : 0 ≤ k)
    (hg : Represented T.G.D T.G.E g) {q : Query (Vec U)}
    (hc : T.child.Oracle (T.transpose g) k q)
    {d : Vec V} {j : ℝ} (hj : 0 < j) (hb : 0 ≤ g d) (hv : T.G.tv d ≤ j)
    (hl : ∀ i ∈ T.nodes, 0 < T.J i → j * |g (T.localDir i)| ≤ g d * T.J i)
    (ht : j * T.transpose g q.d ≤ g d * q.J) :
    T.G.Oracle g (loss χ A k) ⟨T.liftPrice q.p,T.fixed + q.gamma,d,j⟩ :=
  ⟨h.price hk hc.price,h.cut hk hg hc.cut hj hb hv hl ht⟩

end Valid
end
end WM.Lift.Diagram
