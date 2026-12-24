import BinaryNear.Quick
import BinaryNear.Process

/-!
One size check per feasible simple instance. All weighted calls in the
large branch share the same depth and the same size bound.
-/
namespace WM.BinaryNear
open Near Machine Machine.Code
noncomputable section

def choose (t : Plan) (i : Input ℝ) :=
  if Near.test t (level i) then solve (reduceAt t) i else quick i
def bill (t : Plan) (L : ℕ) :=
  if Near.test t L then price L (normal t L) + fee t L + 40 else Near.charge t L

namespace P

def choose (t : Plan) : Code ℝ (BinaryNear.choose t) :=
  (Near.P.level.pair arg).seq (branch (arg.fst.seq (Near.P.test t))
    (atLevel (reduceAt t)) (arg.snd.seq quick))

theorem fast_time (t : Plan) (i : Input ℝ) (h : Near.test t (level i) = true) :
    (choose t).time i ≤ (solve (reduceAt t)).time i + (Near.P.test t).time (level i) + 40 := by
  unfold choose solve; scalar_time; rw [if_pos h]; omega

theorem small_time (t : Plan) (i : Input ℝ) (h : Near.test t (level i) ≠ true) :
    (choose t).time i ≤ quick.time i + (Near.P.test t).time (level i) + Near.P.level.time i + 50 := by
  unfold choose; scalar_time; rw [if_neg h]; omega

theorem optimal (t : Plan) {G : Instance ℝ} (hs : Simple G) (hp : ∃ m, Perfect G m) :
    Cheapest G (BinaryNear.choose t G.input) ∧
      (choose t).time G.input ≤ bill t (level G.input) := by
  have ht := Near.P.test_time t (level G.input)
  by_cases h : Near.test t (level G.input)=true
  · rw [BinaryNear.choose,bill,if_pos h,if_pos h]
    exact ⟨correct (certified t h) hs hp,(fast_time _ _ h).trans
      (Nat.add_le_add_right (Nat.add_le_add (solve_time (certified t h) hs hp) ht) _)⟩
  · rw [BinaryNear.choose,bill,if_neg h,if_neg h,charge,if_neg h]
    have hb := (parameters hp).1
    have hh : Near.P.level.time G.input ≤ 290*2^(level G.input)+310 :=
      (Near.P.level_time _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 290 hb) _)
    have ha : G.m ≤ 2^(level G.input) := (Nat.le_add_right _ _).trans hb
    have hq := (quick_time G).trans
      (Nat.mul_le_mul_left 1200 (Nat.pow_le_pow_left (Nat.add_le_add_right ha 1) 3))
    refine ⟨quick_correct hp,(small_time _ _ h).trans ?_⟩
    unfold Near.tests; omega

end P
end
end WM.BinaryNear
