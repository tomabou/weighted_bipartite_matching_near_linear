import WeightedMatching.Trie.Basic

/-! A single descent stores the off-path subtrees. One backwards scan
constructs the new spine with its summaries. -/
namespace WM.Trie
open Machine
variable {A : Type}

abbrev Crumb (A : Type) := Bool × T A
abbrev Trail (A : Type) := T A × ℕ × List (Crumb A)

def step (x : Trail A) : Trail A :=
  let t := x.1
  let i := x.2.1
  let b := even i
  (if b then left t else right t,i/2,(b,if b then right t else left t)::x.2.2)

def rise (f : Join A) (t : T A) (a : Crumb A) :=
  if a.1 then link f t a.2 else link f a.2 t

def walk (n : ℕ) (t : T A) (i : ℕ) := step^[n] (t,i,[])

theorem at_leaf (n : ℕ) (x : Trail A) : summary (step^[n] x).1 = get n x.1 x.2.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply,ih,get]; rfl

theorem rise_all (f : Join A) (n : ℕ) (x : Trail A) (a : Option A) :
    (step^[n] x).2.2.foldl (rise f) (.node a .empty .empty) =
      x.2.2.foldl (rise f) (set f n x.1 x.2.1 a) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,set]
    simp only [step,List.foldl_cons,rise]
    split <;> rfl

theorem length (n : ℕ) (x : Trail A) : (step^[n] x).2.2.length = n + x.2.2.length := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih]
    simp only [step,List.length_cons]
    omega

theorem walk_length (n i : ℕ) (t : T A) : (walk n t i).2.2.length = n :=
  length n (t,i,[])

theorem walk_get (n i : ℕ) (t : T A) : summary (walk n t i).1 = get n t i :=
  at_leaf _ _

theorem walk_set (f : Join A) (n i : ℕ) (t : T A) (a : Option A) :
    (walk n t i).2.2.foldl (rise f) (.node a .empty .empty) = set f n t i a :=
  rise_all f n (t,i,[]) a

end WM.Trie
