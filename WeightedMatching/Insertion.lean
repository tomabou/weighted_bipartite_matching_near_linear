import WeightedMatching.ScanInv
import Mathlib.Data.List.Sort

/-!
# Stable insertion sort

The right scan carries the suffix and the result of inserting the new
element into it. The suffix is shared after a successful comparison.
-/
namespace WM.Machine.Code

variable {W A : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {r : A → A → Prop} [DecidableRel r]
variable (cmp : Code W (fun x : A × A => decide (r x.1 x.2)))

abbrev Ins (A : Type) := (A × List A) × (List A × List A) × A

def insertStep (r : A → A → Prop) [DecidableRel r] (x : Ins A) :=
  let t := x.2.2 :: x.2.1.1
  (t, if r x.1.1 x.2.2 then x.1.1 :: t else x.2.2 :: x.2.1.2)

def insertStepCode : Code W (insertStep r) :=
  let t : Code W (fun x : Ins A => x.2.2 :: x.2.1.1) := arg.snd.snd.binary arg.snd.fst.fst .cons
  (t.pair (branch ((arg.fst.fst.pair arg.snd.snd).seq cmp)
    (arg.fst.fst.binary t .cons) (arg.snd.snd.binary arg.snd.fst.snd .cons))).castFun
    (fun x => by simp [insertStep])

theorem inserted (a : A) (l : List A) :
    l.foldr (fun b t => insertStep r ((a,l),t,b)) ([],[a]) = (l,l.orderedInsert r a) := by
  suffices ∀ s : List A, l.foldr (fun b t => insertStep r ((a,s),t,b)) ([],[a]) =
      (l,l.orderedInsert r a) from this l
  intro s
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldr_cons, ih]
    simp [insertStep,List.orderedInsert]

def insertCode : Code W (fun x : A × List A => x.2.orderedInsert r x.1) :=
  (backward arg.snd ((atom .nil).pair (arg.fst.binary (atom .nil) .cons))
    (insertStepCode cmp)).snd.castFun (fun x => congrArg Prod.snd (inserted x.1 x.2))

def insertion : Code W (List.insertionSort r) :=
  (backward (l := fun l : List A => l) arg (atom .nil)
    (f := fun x => List.orderedInsert r x.2.2 x.2.1)
    ((arg.snd.snd.pair arg.snd.fst).seq (insertCode cmp))).castFun (by
      intro l
      induction l with
      | nil => rfl
      | cons b bs ih => exact congrArg (List.orderedInsert r b) ih)

variable {k : ℕ}

theorem insert_step_le (h : ∀ x, cmp.time x ≤ k) (x : Ins A) :
    (insertStepCode cmp).time x ≤ 60+k := by
  have hh := h (x.1.1,x.2.2)
  unfold insertStepCode
  simp only [time_castFun,arg,fst,snd,binary,time_pair,time_branch,time_seq,time_atom,WM.Machine.Op.steps]
  split <;> omega

theorem insert_le (h : ∀ x, cmp.time x ≤ k) (x : A × List A) :
    (insertCode cmp).time x ≤ (85+k)*x.2.length+19 := by
  unfold insertCode
  rw [time_castFun, snd, time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (backward_le _ _ _ _ (60+k) (fun _ _ _ => insert_step_le cmp h _)) _) _)
  simp only [arg, fst, snd, binary,time_pair,time_seq,time_atom,WM.Machine.Op.steps,Nat.add_mul]
  omega

theorem insertion_le (h : ∀ x, cmp.time x ≤ k) (l : List A) :
    (insertion cmp).time l ≤ (85+k)*l.length*l.length + 56*l.length + 7 := by
  unfold insertion
  rw [time_castFun]
  apply le_trans (backward_inv _ _ _ _ ((85+k)*l.length+31)
    (fun n t => t.length = n) rfl ?_)
  · simp only [arg,time_atom,WM.Machine.Op.steps,Nat.add_mul,Nat.mul_assoc]
    omega
  · intro a _ n hn t ht
    refine ⟨?_,by simp only [List.orderedInsert_length,ht]⟩
    have hle := insert_le cmp h (a,t)
    dsimp only at hle
    have hm := Nat.mul_le_mul_left (85+k) (show t.length ≤ l.length by omega)
    simp only [arg,fst,snd,time_pair,time_seq,time_atom,WM.Machine.Op.steps]
    omega

end WM.Machine.Code
