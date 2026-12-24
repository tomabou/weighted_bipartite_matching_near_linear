import WeightedMatching.Greedy.RepeatCode

namespace WM.Machine.Code
variable {W A Γ : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
theorem branch_sum {c : Γ → Bool} {f g : Γ → A}
    (test : Code W c) (p : Code W f) (q : Code W g) (x : Γ) :
    (branch test p q).time x ≤ test.time x+p.time x+q.time x+1 := by
  rw [time_branch]
  split <;> omega
end WM.Machine.Code
