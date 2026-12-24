import BitBound.Arithmetic
import BitBound.Trace

/-!
A grade is a binary tree of ranks. A list, tree or array carries a
single common grade for its entries. A product or sum has independent
grades for its two components. Grade zero works for every shape.
-/
namespace WM.Bits
open Machine

inductive Grade where
  | leaf (n : ℕ)
  | fork (l r : Grade)

namespace Grade

def bot := leaf 0
def rank : Grade → ℕ
  | leaf n => min n cap
  | _ => 0
def left : Grade → Grade
  | fork l _ => l
  | _ => bot
def right : Grade → Grade
  | fork _ r => r
  | _ => bot

def pair : Grade → Grade → Grade
  | leaf 0, leaf 0 => bot
  | x,y => fork x y

def sub : Grade → Grade → Bool
  | leaf n, leaf m => decide (n≤m)
  | leaf n, fork _ _ => decide (n=0)
  | fork a b, fork c d => sub a c && sub b d
  | fork _ _, leaf _ => false

theorem reflexive (a : Grade) : sub a a = true := by
  induction a with
  | leaf => simp [sub]
  | fork a b ha hb => simp [sub,ha,hb]

theorem low (a : Grade) : sub bot a = true := by cases a <;> simp [bot,sub]
theorem bounded (a : Grade) : a.rank ≤ cap := by cases a <;> simp [rank]

variable {a b : Grade}
theorem rank_le (h : sub a b=true) : a.rank ≤ b.rank := by
  cases a <;> cases b <;> simp [rank,sub] at h ⊢
  · exact Or.inl h
  · simp [h]
theorem left_le (h : sub a b=true) : sub a.left b.left=true := by
  cases a <;> cases b <;> simp only [left,sub,Bool.and_eq_true,Bool.false_eq_true] at h ⊢
  · exact low _
  · exact low _
  · exact h.1
theorem right_le (h : sub a b=true) : sub a.right b.right=true := by
  cases a <;> cases b <;> simp only [right,sub,Bool.and_eq_true,Bool.false_eq_true] at h ⊢
  · exact low _
  · exact low _
  · exact h.2
@[simp] theorem left_pair (a b : Grade) : (pair a b).left=a := by
  unfold pair; split <;> rfl
@[simp] theorem right_pair (a b : Grade) : (pair a b).right=b := by
  unfold pair; split <;> rfl
end Grade

class Data (A : Type) where
  ok : Window → Grade → A → Prop
  grow : ∀ {w v a b x}, Later w v → Grade.sub a b=true → ok w a x → ok v b x

export Data (ok)
variable {A B : Type} {w v : Window} {a b : Grade}

theorem keep [Data A] {x : A} (h : Later w v) (t : ok w a x) : ok v a x :=
  Data.grow h (Grade.reflexive _) t
theorem widen [Data A] {x : A} (h : Grade.sub a b=true) (t : ok w a x) : ok w b x :=
  Data.grow (Later.refl _) h t

instance index : Data ℕ where
  ok w a n := Fits w a.rank n
  grow h k t := Fits.lift t h (Grade.rank_le k)
instance scalar : Data ℝ where
  ok w a x := Fits w a.rank x
  grow h k t := Fits.lift t h (Grade.rank_le k)
instance flag : Data Bool where
  ok _ _ _ := True
  grow _ _ _ := trivial
instance unit : Data Unit where
  ok _ _ _ := True
  grow _ _ _ := trivial

instance prod [Data A] [Data B] : Data (A × B) where
  ok w g x := ok w g.left x.1 ∧ ok w g.right x.2
  grow h k t := ⟨Data.grow h (Grade.left_le k) t.1,Data.grow h (Grade.right_le k) t.2⟩
instance sum [Data A] [Data B] : Data (A ⊕ B) where
  ok w g x := x.elim (ok w g.left) (ok w g.right)
  grow := by
    intro w v a b x h k t
    cases x
    · exact Data.grow h (Grade.left_le k) t
    · exact Data.grow h (Grade.right_le k) t
instance opt [Data A] : Data (Option A) where
  ok w g x := x.elim True (ok w g)
  grow := by
    intro w v a b x h k t
    cases x
    · exact trivial
    · exact Data.grow h k t
instance list [Data A] : Data (List A) where
  ok w g x := ∀ e ∈ x, ok w g e
  grow h k t := fun e he => Data.grow h k (t e he)

def treeOK [Data A] (w : Window) (g : Grade) : BinaryCell A → Prop
  | .empty => True
  | .node x l r => ok w g x ∧ treeOK w g l ∧ treeOK w g r
instance tree [Data A] : Data (BinaryCell A) where
  ok := treeOK
  grow := by
    intro w v a b x h k t
    induction x with
    | empty => exact trivial
    | node x l r il ir =>
      simp only [treeOK] at t ⊢
      exact ⟨Data.grow h k t.1,il t.2.1,ir t.2.2⟩
instance buffer [Data A] : Data (Buffer A) where
  ok w g x := ∀ n, ok w g (x n)
  grow h k t := fun n => Data.grow h k (t n)

variable [Data A] [Data B]
theorem both {x : A} {y : B} (hx : ok w a x) (hy : ok w b y) :
    ok w (Grade.pair a b) (x,y) := by
  change ok _ (Grade.pair a b).left x ∧ ok _ (Grade.pair a b).right y
  rw [Grade.left_pair,Grade.right_pair]
  exact ⟨hx,hy⟩

theorem unpack {z : A × B} (h : ok w (Grade.pair a b) z) :
    ok w a z.1 ∧ ok w b z.2 := by
  change ok _ (Grade.pair a b).left z.1 ∧ ok _ (Grade.pair a b).right z.2 at h
  rwa [Grade.left_pair,Grade.right_pair] at h

end WM.Bits
