import BitBound.Expressions
namespace WM.Bits.Atom
open Machine Grade

private theorem move {A B : Type} [Data A] [Data B] {f : A → B}
    (op : Op ℝ f) (i o : Grade) (empty : ∀ x, op.scalars x=[])
    (h : ∀ w x, ok w i x → ok w o (f x)) : Safe (.atom op) i o := by
  intro w x hx
  simp only [Code.run,Op.eval_eq,Code.trace,empty]
  exact ⟨w,.empty ..,h w x hx⟩

theorem pass {A : Type} [Data A] (i : Grade) :
    Safe (.atom (.pass (A:=A))) i i :=
  move _ _ _ (fun _ => rfl) (fun _ _ h => h)

theorem left {A B : Type} [Data A] [Data B] (i : Grade) :
    Safe (.atom (.left (A:=A) (B:=B))) i i.left :=
  move _ _ _ (fun _ => rfl) (fun _ _ h => h.1)
theorem right {A B : Type} [Data A] [Data B] (i : Grade) :
    Safe (.atom (.right (A:=A) (B:=B))) i i.right :=
  move _ _ _ (fun _ => rfl) (fun _ _ h => h.2)
theorem flag {A : Type} (b : Bool) [Data A] (i : Grade) :
    Safe (.atom (.flag (A:=A) b)) i bot :=
  move _ _ _ (fun _ => rfl) (fun _ _ _ => trivial)
theorem negB (i : Grade) : Safe (.atom .negB) i bot :=
  move _ _ _ (fun _ => rfl) (fun _ _ _ => trivial)
theorem andB (i : Grade) : Safe (.atom .andB) i bot :=
  move _ _ _ (fun _ => rfl) (fun _ _ _ => trivial)
theorem orB (i : Grade) : Safe (.atom .orB) i bot :=
  move _ _ _ (fun _ => rfl) (fun _ _ _ => trivial)

theorem head? {A : Type} [Data A] (i : Grade) :
    Safe (.atom (.head? (A:=A))) i i := by
  apply move _ _ _ (fun _ => rfl)
  intro w x hx
  cases x with
  | nil => exact trivial
  | cons x l => exact hx _ List.mem_cons_self
theorem tail {A : Type} [Data A] (i : Grade) :
    Safe (.atom (.tail (A:=A))) i i :=
  move _ _ _ (fun _ => rfl) (fun _ _ h _ he => h _ (List.mem_of_mem_tail he))
theorem nil {A B : Type} [Data A] [Data B] (i : Grade) :
    Safe (.atom (.nil (A:=A) (B:=B))) i bot :=
  move _ _ _ (fun _ => rfl) (fun _ _ _ _ h => (List.not_mem_nil h).elim)
theorem cons {A : Type} [Data A] (i o : Grade)
    (ha : i.left.sub o=true) (hb : i.right.sub o=true) :
    Safe (.atom (.cons (A:=A))) i o := by
  apply move _ _ _ (fun _ => rfl)
  intro w x hx e he
  rcases List.mem_cons.mp he with h|h
  · subst e; exact widen ha hx.1
  · exact widen hb (hx.2 _ h)

theorem empty {A B : Type} [Data A] [Data B] (i : Grade) :
    Safe (.atom (.empty (A:=A) (B:=B))) i bot :=
  move _ _ _ (fun _ => rfl) (fun _ _ _ => trivial)
theorem node {A : Type} [Data A] (i o : Grade) (ha : i.left.sub o=true)
    (hb : i.right.left.sub o=true) (hc : i.right.right.sub o=true) :
    Safe (.atom (.node (A:=A))) i o := by
  apply move _ _ _ (fun _ => rfl)
  intro w x hx
  change treeOK w o (.node _ _ _)
  rw [treeOK]
  exact ⟨widen ha hx.1,widen hb hx.2.1,widen hc hx.2.2⟩
theorem parts {A : Type} [Data A] (i : Grade) :
    Safe (.atom (.parts (A:=A))) i (i.pair (i.pair i)) := by
  apply move _ _ _ (fun _ => rfl)
  intro w x hx
  cases x with
  | empty => exact trivial
  | node x l r =>
    change treeOK w i (.node x l r) at hx
    rw [treeOK] at hx
    have hl : ok w i l := hx.2.1
    have hr : ok w i r := hx.2.2
    exact both hx.1 (both hl hr)

theorem none {A B : Type} [Data A] [Data B] (i : Grade) :
    Safe (.atom (.none (A:=A) (B:=B))) i bot :=
  move _ _ _ (fun _ => rfl) (fun _ _ _ => trivial)
theorem some {A : Type} [Data A] (i : Grade) :
    Safe (.atom (.some (A:=A))) i i :=
  move _ _ _ (fun _ => rfl) (fun _ _ h => h)
theorem present {A : Type} [Data A] (i : Grade) :
    Safe (.atom (.present (A:=A))) i bot :=
  move _ _ _ (fun _ => rfl) (fun _ _ _ => trivial)
theorem getD {A : Type} [Data A] (i o : Grade)
    (ha : i.left.sub o=true) (hb : i.right.sub o=true) :
    Safe (.atom (.getD (A:=A))) i o := by
  apply move _ _ _ (fun _ => rfl)
  rintro w ⟨_|x,y⟩ hx
  · exact widen hb hx.2
  · exact widen ha (show ok _ _ x from hx.1)
end WM.Bits.Atom
