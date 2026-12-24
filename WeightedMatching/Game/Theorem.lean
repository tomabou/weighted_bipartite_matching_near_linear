import WeightedMatching.Game.Survey

/-! Deterministic cut player. Height is a compiler parameter. A fixed
height suffices with a positive power of the size bound as the group limit.
The cost of a group is charged once per invocation, in proportion to its
own number of vertices. -/
namespace WM.Route.Game
open Machine Machine.Code
noncomputable section

def strategy : ℕ → Finder
  | 0 => survey (fun y => smallTrial y.2)
  | j+1 => survey (trial (strategy j))

def capacity (x : Env) (j : ℕ) := width x^(j+2)
def complexity : ℕ → Env → ℕ
  | 0,x => findPrice x 0
  | j+1,x => findPrice x (complexity j (child x))

def P.strategy : (j : ℕ) → Code ℝ (Game.strategy j)
  | 0 => P.survey (arg.snd.seq P.smallTrial)
  | j+1 => P.survey (P.trial (strategy j))

structure Tuned (x : Env) (j : ℕ) : Prop where
  log : 2 ≤ lg x
  height : groups x ≤ lg x
  big : 32 ≤ width x
  space : rounds x * 2^lg x ≤ 2^bits x
  scale : jump x^(j+1) = rate x

variable {x : Env} {j : ℕ}

theorem Tuned.positive (h : Tuned x j) : 0 < jump x := by
  have := h.log
  have := rounds_pos x
  unfold jump load
  positivity

theorem Tuned.setting (h : Tuned x j) : Setting x :=
  ⟨h.big,h.height,h.space,by
    rw [← h.scale,pow_succ]
    exact Nat.le_mul_of_pos_left _ (pow_pos h.positive _)⟩

theorem Tuned.down (h : Tuned x (j+1)) : Tuned (child x) j := by
  refine ⟨h.log,h.height,h.big,h.space,?_⟩
  change jump x^(j+1) = rate x/jump x
  rw [← h.scale,pow_succ _ (j+1),Nat.mul_div_cancel _ h.positive]

theorem core (h : Tuned x j) :
    Finds (P.strategy j) x (capacity x j) (complexity j x) := by
  induction j generalizing x with
  | zero =>
    rw [P.strategy,complexity]
    apply P.survey_spec h.setting
    intro a ha hs _
    obtain ⟨he,ht⟩ := P.small_spec ha hs 0
    have := budget_ge x a 0
    refine ⟨he,?_⟩
    scalar_time; unfold trialCost at *; ring_nf at *; omega
  | succ j ih =>
    rw [P.strategy,complexity]
    apply P.survey_spec h.setting
    intro a ha hs hz
    have he : capacity x (j+1) = width x * capacity (child x) j := by
      change width x^(j+2+1) = width x * width x^(j+2)
      rw [pow_succ']
    rw [he] at hs
    exact P.trial_spec ha h.height hs hz (ih h.down)

end
end WM.Route.Game
