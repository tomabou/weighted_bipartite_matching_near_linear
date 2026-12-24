import WeightedMatching.Repeat

/-! Sparse fixed-depth radix maps. Only the paths touched by an update
are copied. An empty cell represents an empty subtree at every height. -/
namespace WM.Trie
open Machine

abbrev T (A : Type) := BinaryCell (Option A)
abbrev Join (A : Type) := Option A × Option A → Option A
variable {A : Type}

def openCell (t : T A) : Option A × T A × T A :=
  t.parts.getD (none,.empty,.empty)
def summary (t : T A) := (openCell t).1
def left (t : T A) := (openCell t).2.1
def right (t : T A) := (openCell t).2.2

def even (i : ℕ) := decide (i = (i/2)*2)

def get : ℕ → T A → ℕ → Option A
  | 0, t, _ => summary t
  | n+1, t, i => get n (if even i then left t else right t) (i/2)

def link (f : Join A) (l r : T A) : T A := .node (f (summary l,summary r)) l r

def set (f : Join A) : ℕ → T A → ℕ → Option A → T A
  | 0, _, _, a => .node a .empty .empty
  | n+1, t, i, a =>
    if even i then link f (set f n (left t) (i/2) a) (right t)
    else link f (left t) (set f n (right t) (i/2) a)

@[simp] theorem summary_link (f : Join A) (l r : T A) :
    summary (link f l r) = f (summary l,summary r) := rfl
@[simp] theorem left_link (f : Join A) (l r : T A) : left (link f l r) = l := rfl
@[simp] theorem right_link (f : Join A) (l r : T A) : right (link f l r) = r := rfl
@[simp] theorem left_empty : left (.empty : T A) = .empty := rfl
@[simp] theorem right_empty : right (.empty : T A) = .empty := rfl
@[simp] theorem summary_empty : summary (.empty : T A) = none := rfl

@[simp] theorem get_empty (n i : ℕ) : get n (.empty : T A) i = none := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [get,left_empty,right_empty,ite_self,ih]

theorem half {n i : ℕ} (h : i < 2^(n+1)) : i/2 < 2^n :=
  (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at h)

@[simp] theorem get_set_self (f : Join A) (n : ℕ) (t : T A) (i : ℕ) (a : Option A) :
    get n (set f n t i a) i = a := by
  induction n generalizing t i with
  | zero => rfl
  | succ n ih => rw [get,set]; split <;> simp only [left_link,right_link,ih]

theorem get_set_ne (f : Join A) {n i j : ℕ} (t : T A) (a : Option A)
    (hi : i < 2^n) (hj : j < 2^n) (hne : j ≠ i) :
    get n (set f n t i a) j = get n t j := by
  induction n generalizing t i j with
  | zero => rw [pow_zero] at hi hj; omega
  | succ n ih =>
    have hp : even i = even j → j/2 ≠ i/2 := by
      simp only [even,decide_eq_decide]
      omega
    rw [get,set,get]
    split_ifs with he hi' hi' <;> simp only [left_link,right_link]
    · exact ih _ (half hi) (half hj) (hp (hi'.trans he.symm))
    · exact ih _ (half hi) (half hj) (hp (by simp_all only [Bool.not_eq_true]))

theorem get_set (f : Join A) {n i j : ℕ} (t : T A) (a : Option A)
    (hi : i < 2^n) (hj : j < 2^n) :
    get n (set f n t i a) j = if j = i then a else get n t j := by
  split
  · subst j; exact get_set_self _ _ _ _ _
  · exact get_set_ne f t a hi hj (by assumption)

def Built (f : Join A) : ℕ → T A → Prop
  | 0, _ => True
  | n+1, t => summary t = f (summary (left t),summary (right t)) ∧
    Built f n (left t) ∧ Built f n (right t)

theorem built_empty {f : Join A} (hf : f (none,none) = none) (n : ℕ) :
    Built f n .empty := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨hf.symm,ih,ih⟩

theorem Built.set {f : Join A} {n : ℕ} {t : T A} (h : Built f n t) (i : ℕ) (a : Option A) :
    Built f n (Trie.set f n t i a) := by
  induction n generalizing t i with
  | zero => trivial
  | succ n ih =>
    rw [Built] at h
    rw [Trie.set]
    split
    · exact ⟨rfl,ih h.2.1 _,h.2.2⟩
    · exact ⟨rfl,h.2.1,ih h.2.2 _⟩

def lookup (n : ℕ) (t : T A) (i : ℕ) (a : A) := (get n t i).getD a

def first : Join A := fun x => x.1.elim x.2 some

end WM.Trie
