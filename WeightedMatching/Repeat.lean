import WeightedMatching.ScanTime
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Ring.Defs

/-! Fixed-count loops use the same bounded control structure as early exits. -/
namespace WM.Machine
open Code
variable {W Γ A : Type}

theorem iterate_all (f : A → A) (n : ℕ) (a : A) :
    iterate (fun t => (Sum.inl (f t) : A ⊕ A)) n a = Sum.inl (f^[n] a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (f a)

namespace Code
section
variable [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {n : Γ → ℕ} {z : Γ → A} {f : Γ × A → A}

def times (fuel : Code W n) (init : Code W z) (body : Code W f) :
    Code W (fun x => (fun a => f (x,a))^[n x] (z x)) :=
  (caseSum (loop fuel init (body.inl (B := A))) arg.snd arg.snd).castFun (fun x => by
    rw [iterate_all]
    rfl)

theorem times_inv (fuel : Code W n) (init : Code W z) (body : Code W f) (x : Γ)
    (P : A → Prop) (k : ℕ) (hz : P (z x))
    (h : ∀ a, P a → body.time (x,a) ≤ k ∧ P (f (x,a))) :
    (times fuel init body).time x ≤ fuel.time x + init.time x + (7+k)*n x + 9 := by
  unfold times
  rw [time_castFun,time_caseSum,iterate_all]
  simp only [Sum.elim,arg,snd,time_seq,time_atom,WM.Machine.Op.steps]
  have hl := loop_le fuel init (body.inl (B := A)) x P (k+1) hz (by
    intro a ha
    exact ⟨by rw [time_inl]; exact Nat.add_le_add_right (h a ha).1 1,
      by intro b he; rw [← Sum.inl.inj he]; exact (h a ha).2⟩)
  rw [show 6+(k+1) = 7+k by omega] at hl
  omega

theorem times_le (fuel : Code W n) (init : Code W z) (body : Code W f) (x : Γ) (k : ℕ)
    (h : ∀ a, body.time (x,a) ≤ k) :
    (times fuel init body).time x ≤ fuel.time x + init.time x + (7+k)*n x + 9 :=
  times_inv _ _ _ _ (fun _ => True) k trivial (fun a _ => ⟨h a,trivial⟩)

def nat : (n : ℕ) → Code W (fun _ : Γ => n)
  | 0 => .atom .zeroI
  | n+1 => (nat n).binary (atom .oneI) .plusI

theorem nat_time (n : ℕ) (x : Γ) : (nat (W := W) n).time x = 4*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nat,binary,time_seq,time_pair,time_atom,time_atom,ih]; simp only [Op.steps]
    omega

def powI : (k : ℕ) → Code W (fun x : ℕ => x^k)
  | 0 => .atom .oneI
  | k+1 => (powI k).binary arg .mulI

theorem powI_time (k : ℕ) (x : ℕ) : (powI (W := W) k).time x = 4*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [powI,binary,time_seq,time_pair,arg,time_atom,time_atom,ih]; simp only [Op.steps]
    omega

end

variable [Semiring W] [Div W] [Sub W] [LinearOrder W]

def constant : (n : ℕ) → Code W (fun _ : Γ => (n : W))
  | 0 => (atom .zero).castFun (fun _ => Nat.cast_zero.symm)
  | n+1 => ((constant n).binary (atom .one) .plus).castFun (fun _ => (Nat.cast_succ n).symm)

theorem constant_time (n : ℕ) (x : Γ) : (constant (W := W) n).time x = 4*n+1 := by
  induction n with
  | zero => rw [constant,time_castFun,time_atom,WM.Machine.Op.steps]
  | succ n ih =>
    rw [constant,time_castFun,binary,time_seq,time_pair,time_atom,time_atom,ih]; simp only [Op.steps]
    omega

def powW : (k : ℕ) → Code W (fun x : W => x^k)
  | 0 => (atom .one).castFun (fun _ => (pow_zero _).symm)
  | k+1 => ((powW k).binary arg .times).castFun (fun _ => (pow_succ _ k).symm)

theorem powW_time (k : ℕ) (x : W) : (powW k).time x = 4*k+1 := by
  induction k with
  | zero => rw [powW,time_castFun,time_atom,WM.Machine.Op.steps]
  | succ k ih =>
    rw [powW,time_castFun,binary,time_seq,time_pair,arg,time_atom,time_atom,ih]; simp only [Op.steps]
    omega

end Code
end WM.Machine
