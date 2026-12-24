import WeightedMatching.HK.Theorem
import WeightedMatching.Parallel.Programs
import WeightedMatching.Scale.Bipartite

/-! Interfaces to the reduction step and the final algorithm. All cost
inequalities apply to the supplied programs, for arbitrary incoming
scratch memory. -/
namespace WM
open Machine

/-- Both projections refer to the very same evaluation. The final scratch
state is discarded only at the outer interface. -/
def Machine.Cmd.observe {W Γ A σ : Type} [Zero W] [One W] [Mul W] [Div W] [Add W]
    [Sub W] [LinearOrder W] {f : Effect σ Γ A} (p : Cmd W f) (x : Γ) (s : σ) :
    Run A :=
  let r := p.run x s
  ⟨r.val.1,r.time⟩

abbrev Bound := ℕ → ℕ → ℕ

def Increasing (b : Bound) := ∀ n m n' m', n ≤ n' → m ≤ m' → b n m ≤ b n' m'

theorem rate_mono : Increasing rate := by
  intro n m n' m' hn hm
  exact Nat.add_le_add_left (Nat.mul_le_mul hm (Nat.le_sqrt.mpr ((Nat.sqrt_le _).trans (min_le_min hn (Nat.mul_le_mul_left 2 hm))))) _

variable {σ : Type}

abbrev RedFn (σ : Type) := Effect σ (Input ℝ × Edges ℝ) (Edges ℝ)
abbrev PerfFn (σ : Type) := Effect σ (Input ℝ) (Option (Edges ℝ))
abbrev FullFn (σ : Type) := Effect σ (Input ℝ) (Answers ℝ)

/-- The domain restriction belongs only to the internal edge reducer. -/
def Reduces {f : RedFn σ} (p : Cmd ℝ f) (b : Bound) : Prop :=
  ∀ (G : Instance ℝ) (M : Edges ℝ), Simple G → Perfect G M → ∀ s,
    Reduced G (f (G.input,M) s).1 ∧ p.time (G.input,M) s ≤ b G.n G.m

def SolvesPerfect {f : PerfFn σ} (p : Cmd ℝ f) (b : Bound) : Prop :=
  ∀ (G : Instance ℝ) s, PerfectAnswer G (f G.input s).1 ∧ p.time G.input s ≤ b G.n G.m

def Solves {f : FullFn σ} (p : Cmd ℝ f) (b : Bound) : Prop :=
  ∀ (G : Instance ℝ) s, ∃! r,
    p.run G.input s = r ∧ CorrectAnswers G r.val.1 ∧ r.time ≤ b G.n G.m

theorem m_rate (G : Instance ℝ) : G.m ≤ rate G.n G.m :=
  (HK.edges_sqrt G).trans (Nat.le_add_left _ _)

theorem one_rate (n m : ℕ) : 1 ≤ rate n m := Nat.le_add_right _ _

theorem restricted_rate {G : Instance ℝ} {E : Edges ℝ} (hs : E.Sublist G.edges) :
    rate (G.restrict hs).n (G.restrict hs).m ≤ rate G.n G.m :=
  rate_mono _ _ _ _ le_rfl hs.length_le

end WM
