import WeightedMatching.Problem
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Sqrt

namespace WM

abbrev Answers (W : Type) := Option (Edges W) × Edges W

def CorrectAnswers {W : Type} [AddCommMonoid W] [LE W]
    (G : Instance W) (y : Answers W) : Prop :=
  PerfectAnswer G y.1 ∧ Best G.edges wt y.2

/-- At most `2*m` vertices can be incident to an edge. The running
time does not grow with a list of isolated vertices described by counts. -/
def rate (n m : ℕ) := 1 + m * Nat.sqrt (min n (2*m))

end WM
