import Near.Reduce
import Near.Driver
import Near.Real

/-! The size conversion is shared by the two independent matching programs. -/
namespace WM.Near
theorem transfer {G : Instance ℝ} {p C T : ℕ} (hp : ∃ E, Perfect G E)
    (h : T^p ≤ C*(2^(level G.input))^(p+1)) :
    Cost p (C*196608^(p+1)) G.m T := by
  apply h.trans
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (parameters hp).2 _)

end WM.Near
