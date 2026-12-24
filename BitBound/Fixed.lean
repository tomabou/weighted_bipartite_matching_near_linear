import BitBound.Scalar
namespace WM.Bits.Pure
open Machine Grade
noncomputable section

/-! Constants are built by repeated successor. Each power loops through
one fixed factor, so its rank increases at most once. -/
theorem nat {Γ : Type} (n : ℕ) [Data Γ] (i : Grade) :
    Safe (Code.nat (Γ:=Γ) n) i bot := by
  induction n with
  | zero => exact Atom.zeroI _
  | succ n ih =>
    rw [Code.nat,Code.binary]
    exact seq _ _ _ _ _ (pair _ _ _ _ _ ih (Atom.oneI _)) (Atom.plusI _ _ rfl)

theorem constant {Γ : Type} (n : ℕ) [Data Γ] (i : Grade) :
    Safe (Code.constant (Γ:=Γ) n) i bot := by
  induction n with
  | zero =>
    rw [Code.constant]
    exact cast _ _ _ _ (Atom.zero _)
  | succ n ih =>
    rw [Code.constant,Code.binary]
    exact cast _ _ _ _ (seq _ _ _ _ _ (pair _ _ _ _ _ ih (Atom.one _)) (Atom.plus _ _ rfl))

theorem powI (k : ℕ) (i o : Grade) (h : decide (i.rank<o.rank)=true) :
    Safe (Code.powI k) i o := by
  induction k with
  | zero => exact (Atom.oneI i).relax (Grade.reflexive _) (Grade.low _)
  | succ k ih =>
    rw [Code.powI,Code.binary,Code.arg]
    exact seq _ _ _ _ _ (pair _ _ _ _ _ ih (Atom.pass _))
      (Atom.mulI _ _ (by simp [Atom.product,of_decide_eq_true h]))

theorem powW (k : ℕ) (i o : Grade) (h : decide (i.rank<o.rank)=true) :
    Safe (Code.powW k) i o := by
  induction k with
  | zero =>
    rw [Code.powW]
    exact cast _ _ _ _ ((Atom.one i).relax (Grade.reflexive _) (Grade.low _))
  | succ k ih =>
    rw [Code.powW,Code.binary,Code.arg]
    exact cast _ _ _ _ (seq _ _ _ _ _ (pair _ _ _ _ _ ih (Atom.pass _))
      (Atom.times _ _ (by simp [Atom.product,of_decide_eq_true h])))
end
end WM.Bits.Pure
