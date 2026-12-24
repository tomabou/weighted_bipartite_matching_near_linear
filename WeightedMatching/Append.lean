import WeightedMatching.ScanInv

namespace WM.Machine.Code
variable {W Γ A : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {l r : Γ → List A}

/-- Append by traversing just the first argument in reverse order. -/
def append (xs : Code W l) (ys : Code W r) : Code W (fun x => l x ++ r x) :=
  (backward xs ys (f := fun x => x.2.2::x.2.1)
    (arg.snd.snd.binary arg.snd.fst .cons)).castFun
    (by intro x; induction l x <;> simp_all)

theorem append_le (xs : Code W l) (ys : Code W r) (x : Γ) :
    (append xs ys).time x ≤ xs.time x + ys.time x + 38*(l x).length+5 := by
  rw [append,time_castFun]
  exact backward_le _ _ _ _ 13 (by intros; simp [binary,arg,fst,snd])

end WM.Machine.Code
