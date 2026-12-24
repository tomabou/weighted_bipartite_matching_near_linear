import WeightedMatching.Save.Shelf
namespace WM.Save
open Route.Refine Route.Cut Finset
open Trie (T price put)
open Route (Verts)
noncomputable section

variable {X : Verts} {n i j v u : ℕ} {c : Cache} {g : Gains} {s : Shelf} {l : List ℕ}
  {a : Book}
namespace Rep
variable (h : Rep X n g c s)
include h
theorem append (hi : i < 2^n) (hl : l.Nodup) (hs : l.toFinset ⊆ X)
    (hd : DisjointFrom c l.toFinset) :
    Rep X n g (change c (i,.inr l)) (push n g s i l) := by
  have hf : Trie.Fits n l := fun _ hv => h.fit _ (hs (List.mem_toFinset.mpr hv))
  have he : change c (i,.inr l)=Function.update c i ((c i).1 ∪ l.toFinset,(c i).2) := rfl
  rw [he,push]
  refine ⟨h.fit,?_,?_,?_,?_⟩
  · intro j hj; by_cases ht : j=i
    · subst j; rw [Function.update_self]; exact union_subset (h.proper _ hi) hs
    rw [Function.update_of_ne ht]; exact h.proper _ hj
  · intro j hj; rw [entry_write hi hj]; by_cases ht : j=i
    · subst j
      rw [if_pos rfl,Function.update_self]
      have hx : l.Disjoint (entry n s i).1 :=
        fun _ hv hu => disjoint_left.mp (hd i) ((h.member hi _).mp hu) (List.mem_toFinset.mpr hv)
      refine ⟨List.nodup_append.mpr ⟨hl,(h.row hi).1,fun _ hx1 _ hx2 e => hx hx1 (e.symm ▸ hx2)⟩,?_,?_,h.cost hi⟩
      · simp [(h.row hi).2,union_comm]
      · rw [sum_eq _ _ hl,h.amount hi,Save.amount,Save.amount,Save.amount,sum_union (hd i),add_comm]
    rw [Function.update_of_ne ht,if_neg ht]; exact h.exact _ hj
  · intro v hv; rw [tag_write hf (h.fit _ hv)]
    split; exact hi; exact h.bounds _ hv
  · intro v hv j hj
    rw [tag_write hf (h.fit _ hv)]
    by_cases ht : j=i
    · subst j; rw [Function.update_self]
      by_cases hm : v ∈ l <;> simp [hm,h.back _ hv _ hi]
    rw [Function.update_of_ne ht]; split
    · next hm =>
      have : v ∉ (c j).1 := fun hj' => disjoint_left.mp (hd j) hj' (List.mem_toFinset.mpr hm)
      simp [this,Ne.symm ht]
    · exact h.back _ hv _ hj

theorem holder {B : Layer.Base} {k : ℕ} {H : Layer.SetE} {Z : Verts} {r : Owners}
    (ha : Shape B k H Z r c) (hz : Z ⊆ X)
    (hf : Route.Tally.Fit n (names X r)) (hv : v ∈ X) :
    HeldBy c r v (owner (tag n s v) (r v)) := by
  have he (j : ℕ) (hj : v ∈ (c j).1) : tag n s v=j+1 :=
    (h.back _ hv _ (hf _ (((ha.rows j).host hj).name hz))).mpr hj
  have := h.bounds _ hv
  unfold owner
  split
  · next ht => exact ⟨Or.inl rfl,fun j hj => by have := he j hj; omega⟩
  · next ht =>
    exact ⟨Or.inr ((h.back _ hv _ (by omega)).mp (by omega)),fun j hj => by have := he j hj; omega⟩
end Rep
end
end WM.Save
