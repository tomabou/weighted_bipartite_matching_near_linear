import Near.Common
import BitBound.Input
import BitBound.Traffic
import BitBound.Travel

/-!
# Rational bit lengths

The real-valued program is the same on rational inputs. No arithmetic with
the ghost denominators or the binary encodings is charged to the algorithm
because it never performs it. The exponent uses the integral time bound
with p ≥ 1, avoiding a dependence of the polynomial degree on ε.
-/
namespace WM.Bits.Interfaces
local infixr:62 " ⋄ " => Grade.pair

def answerEdge := Grade.bot ⋄ Grade.bot ⋄ Grade.bot ⋄ Grade.leaf 1
def finalGrade := (answerEdge ⋄ answerEdge) ⋄ Grade.bot ⋄ answerEdge ⋄
  Grade.leaf 1 ⋄ Grade.bot ⋄ Grade.bot ⋄ Grade.leaf 1

end WM.Bits.Interfaces

namespace WM.Near
open Machine Bits
noncomputable section

def blank : Memory := (Bits.blank.1,Bits.blank.2.1,Bits.blank.2.2.1)

theorem blank_ok (w : Window) : ok w Grade.bot blank :=
  ⟨(Bits.blank_ok w).1,(Bits.blank_ok w).2.1,(Bits.blank_ok w).2.2.1⟩

def exponent (C B : ℕ) := 2 * (2 * (B + C*(B+1)^2 + 1))^9

/-- Any initial memory fitting the input window is admissible. This
includes the constant zero/empty memory, even on the empty instance. -/
theorem intermediateOn {p : ℕ} (hp : 0 < p) {g : Grade} {C : ℕ}
    {f : FullFn Memory} {a : Cmd ℝ f}
    (hs : SafeM a Grade.bot g) (H : Instance ℚ) {s : Memory}
    (hi : ok (initial H) Grade.bot s)
    (ht : Cost p C (embed H).m (a.observe (embed H).input s).time) :
    ∀ x ∈ a.trace (embed H).input s, Encoded (exponent C (inputBits H)) x := by
  obtain ⟨v,hv,_⟩ := hs (initial H) (embed H).input s ⟨input_ok H,hi⟩
  have hr := (ht.quad hp).trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right (edgeCount H) 1) 2))
  have hv' : v.t ≤ inputBits H + C*(inputBits H+1)^2 :=
    hv.bound.trans (Nat.add_le_add_left hr _)
  intro x hx
  exact (hv.seen x hx).encoded (Nat.mul_le_mul_left 2 (Bits.size.mono hv' (le_refl cap)))

end
end WM.Near

namespace WM.Near
open Bits

theorem digits_bound {a b : ℕ} (h : a ≤ 2^b) : digits a ≤ b+1 := by
  by_cases ha : a=0
  · simp [ha,digits]
  have hl := (Nat.log2_lt (k:=b+1) ha).mpr
    (h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  exact Nat.succ_le_succ (Nat.le_of_lt_succ hl)

/-- The numerator and denominator are now those of the *reduced*
rational. We count a sign and one bit even for the integer zero. -/
theorem reduced_bits {x : ℝ} {b : ℕ} (h : Encoded b x) :
    ∃ q : ℚ, (q : ℝ) = x ∧
      1 + digits q.num.natAbs + digits q.den ≤ 2*b + 3 := by
  obtain ⟨a,d,hd,ha,hb,he⟩ := h
  let q := Rat.divInt a (d:ℤ)
  have h₀ : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn : q.num.natAbs ≤ a.natAbs := by
    dsimp only [q]
    rw [Rat.num_divInt,Int.sign_eq_one_of_pos (Int.natCast_pos.mpr hd),one_mul]
    exact Int.natAbs_ediv_le_natAbs _ _
  have hm : q.den ≤ d := by
    dsimp only [q]
    rw [Rat.den_divInt,if_neg h₀,Int.natAbs_natCast]
    exact Nat.div_le_self _ _
  refine ⟨q,?_,?_⟩
  · simp only [q,Rat.divInt_eq_div,Rat.cast_div,Rat.cast_intCast,Int.cast_natCast]
    exact (div_eq_iff (by positivity : (d:ℝ) ≠ 0)).mpr he.symm
  · have := digits_bound (hn.trans ha)
    have := digits_bound (hm.trans hb)
    omega

end WM.Near
