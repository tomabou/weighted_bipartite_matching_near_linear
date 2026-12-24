import WeightedMatching.Save.Slots
namespace WM.Save
open Route.Refine Route.Cut Finset
open Route (Verts)
open Layer (Base SetE)
noncomputable section

abbrev Edit := ℕ × (ℝ ⊕ List ℕ)
abbrev Edits := List Edit
def reset (i : ℕ) (t : ℝ) : Edit := (i,.inl t)
def peel (b : Notice) : Edit := (b.1,.inr b.2.2)
def alter (a : Slot) (e : Edit) : Slot :=
  match e.2 with
  | .inl t => (∅,t)
  | .inr l => (a.1 ∪ l.toFinset,a.2)
def change (c : Cache) (e : Edit) := Function.update c e.1 (alter (c e.1) e)
def applyEdits (c : Cache) (l : Edits) := l.foldl change c
def news (e : Edit) : List ℕ := e.2.elim (fun _ => [e.1]) (fun _ => [])
def dirty (l : Edits) := l.flatMap news
def ids (l : Edits) := l.map Prod.fst
def work (m : Mass) (l : Edits) := (l.map fun e => e.2.elim (fun _ => 0) (fun w => volume m w.toFinset)).sum
def DisjointFrom (c : Cache) (S : Verts) := ∀ i, Disjoint (c i).1 S
def Allowed (X : Verts) (n : ℕ) (c : Cache) (e : Edit) :=
  e.1 < 2^n ∧ e.2.elim (fun _ => True)
    (fun l => l.Nodup ∧ l.toFinset ⊆ X ∧ DisjointFrom c l.toFinset)
inductive Legal (X : Verts) (n : ℕ) : Cache → Edits → Prop where
  | nil (c : Cache) : Legal X n c []
  | cons {c e l} (ok : Allowed X n c e) (tail : Legal X n (change c e) l) : Legal X n c (e::l)

variable {B : Base} {H : SetE} {X Z : Verts} {k n N i j v : ℕ} {r : Owners}
  {a : Slot} {c : Cache} {l u : Edits} {b : Notice}
@[simp] theorem apply_nil (c : Cache) : applyEdits c []=c := rfl
@[simp] theorem apply_cons (c : Cache) (e : Edit) (l : Edits) :
    applyEdits c (e::l)=applyEdits (change c e) l := rfl
@[simp] theorem apply_append (c : Cache) (l u : Edits) :
    applyEdits c (l++u)=applyEdits (applyEdits c l) u := List.foldl_append
@[simp] theorem ids_append (l u : Edits) : ids (l++u)=ids l++ids u := List.map_append
@[simp] theorem dirty_append (l u : Edits) : dirty (l++u)=dirty l++dirty u := List.flatMap_append
@[simp] theorem work_append (m : Mass) (l u : Edits) : work m (l++u)=work m l+work m u := by
  simp [work]
@[simp] theorem reset_eq (c : Cache) (i : ℕ) (t : ℝ) :
    change c (reset i t)=Function.update c i (∅,t) := rfl
@[simp] theorem peel_eq (c : Cache) (b : Notice) :
    change c (peel b)=Function.update c b.1 ((c b.1).1 ∪ moved b,(c b.1).2) := rfl
@[simp] theorem dirty_reset (i : ℕ) (t : ℝ) : dirty [reset i t]=[i] := rfl
@[simp] theorem dirty_peel (b : Notice) : dirty [peel b]=[] := rfl

theorem Legal.append (h : Legal X n c l) (hu : Legal X n (applyEdits c l) u) : Legal X n c (l++u) := by
  induction h with
  | nil => exact hu
  | cons h _ ih => exact .cons h (ih hu)
theorem legal_reset (hi : i < 2^n) (c : Cache) (t : ℝ) :
    Legal X n c [reset i t] := .cons ⟨hi,trivial⟩ (.nil _)

theorem unchanged (c : Cache) (h : i ∉ ids l) : applyEdits c l i=c i := by
  induction l generalizing c with
  | nil => rfl
  | cons e l ih =>
    simp only [ids,List.map_cons,List.mem_cons,not_or] at h
    rw [apply_cons,ih _ h.2,change,Function.update_of_ne h.1]
theorem price_same (c : Cache) (h : i ∉ dirty l) : (applyEdits c l i).2=(c i).2 := by
  induction l generalizing c with
  | nil => rfl
  | cons e l ih =>
    simp only [dirty,List.flatMap_cons,List.mem_append,not_or] at h
    rw [apply_cons,ih _ h.2,change]; by_cases he : i=e.1
    · rw [he,Function.update_self]; cases hx : e.2
      · simp [news,hx,he] at h
      · simp [alter,hx]
    · rw [Function.update_of_ne he]

theorem stamp_set (k : ℕ) (hi : i < 2^n) (c : Cache) (a : Slot) :
    stamp k n (Function.update c i a)+rank k (c i).2=stamp k n c+rank k a.2 :=
  adjust (f:=fun a => rank k a.2) hi c a

theorem stamp_change (k : ℕ) (hi : i < 2^n) (c : Cache) (a : Slot) :
    stamp k n (Function.update c i a) ≤ stamp k n c+(10*k+1) := by
  have := stamp_set k hi c a; have := rank_le k a.2; omega
end
end WM.Save
