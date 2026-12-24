import WeightedMatching.Save.Times
namespace WM.Save
open Route.Refine Route.Cut Finset
open Route (Verts)
noncomputable section

def bill (m : Mass) (l : List ℕ) := (l.map m).sum
def positive (m : Mass) := ∀ v, 1 ≤ m v
def onList {A : Type} (X : Finset A) (l : List A) := ∀ a ∈ l, a ∈ X

variable {X : Verts} {n i j v u : ℕ} {c : Cache} {g : Gains} {s : Shelf} {l : List ℕ}
  {a : Response} {e : Edit} {m : Mass}

@[simp] theorem bill_nil (m : Mass) : bill m []=0 := rfl
@[simp] theorem bill_cons (m : Mass) (v : ℕ) (l : List ℕ) : bill m (v::l)=m v+bill m l := rfl
@[simp] theorem bill_append (m : Mass) (u l : List ℕ) : bill m (u++l)=bill m u+bill m l := by simp [bill]
theorem bill_eq (m : Mass) (h : l.Nodup) : bill m l=volume m l.toFinset :=
  (List.sum_toFinset _ h).symm
theorem bill_length (h : positive m) (l : List ℕ) : l.length ≤ bill m l := by
  induction l with
  | nil => exact le_rfl
  | cons v l ih => rw [List.length_cons,bill_cons,add_comm]; exact Nat.add_le_add (h v) ih
theorem onList.append {A} {X : Finset A} {u l : List A} (hu : onList X u) (hl : onList X l) :
    onList X (u++l) := fun a hm => (List.mem_append.mp hm).elim (hu a) (hl a)
theorem onList.valid (hl : l.toFinset ⊆ X) : onList X l :=
  fun _ hm => hl (List.mem_toFinset.mpr hm)

theorem bank_set (hi : i < 2^n) (m : Mass) (c : Cache) (a : Slot) :
    bank n m (Function.update c i a)+volume m (c i).1=bank n m c+volume m a.1 :=
  adjust (f:=fun a => volume m a.1) hi c a

namespace Rep
variable (h : Rep X n g c s) (ha : Allowed X n c e)
include h ha
theorem one (w : List ℕ) :
    Rep X n g (change c e) (doOne n g (s,w) e).1 := by
  rcases e with ⟨i,t|l⟩
  · exact h.clear ha.1 t
  · exact h.append ha.1 ha.2.1 ha.2.2.1 ha.2.2.2

theorem touch_sub : onList X (touch n s e) := by
  rcases e with ⟨i,t|l⟩
  · exact fun _ hv => h.proper i ha.1 ((h.member ha.1 _).mp hv)
  · exact onList.valid ha.2.2.1

theorem touch_pay (m : Mass) :
    bill m (touch n s e)+bank n m (change c e) = bank n m c+2*work m [e] := by
  rcases e with ⟨i,t|l⟩
  · have hi : i < 2^n := ha.1
    have hh := bank_set hi m c (∅,t)
    rw [show touch n s (i,.inl t)=(entry n s i).1 from rfl,bill_eq _ (h.row hi).1,(h.row hi).2]
    change volume _ _ + bank n m (Function.update c i (∅,t))=bank n m c+2*(0+0)
    simp only [volume,sum_empty,add_zero] at hh ⊢; omega
  · have hh := bank_set ha.1 m c ((c i).1 ∪ l.toFinset,(c i).2)
    change bill m l+bank n m (Function.update c i ((c i).1 ∪ l.toFinset,(c i).2)) =
      bank n m c+2*(volume m l.toFinset+0)
    rw [bill_eq m ha.2.1]
    change bank n m (Function.update c i ((c i).1 ∪ l.toFinset,(c i).2)) + volume m (c i).1=
      bank n m c+volume m ((c i).1 ∪ l.toFinset) at hh
    unfold volume at hh; rw [sum_union (ha.2.2.2 i)] at hh
    unfold volume at *; omega

theorem tag_same (hv : v ∈ X) (ht : v ∉ touch n s e) (w : List ℕ) :
    tag n (doOne n g (s,w) e).1 v=tag n s v := by
  have hf : Trie.Fits n (touch n s e) := fun _ hu => h.fit _ (h.touch_sub ha _ hu)
  rcases e with ⟨i,t|l⟩
  · exact (tag_write hf (h.fit _ hv) _ _ _ _).trans (if_neg ht)
  · exact (tag_write hf (h.fit _ hv) _ _ _ _).trans (if_neg ht)
end Rep
end
end WM.Save
