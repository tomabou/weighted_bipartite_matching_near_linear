import WeightedMatching.Shard.Theorem

/-! Monotone changes of a partition of a fixed set of original vertices.
The list in a message is explicitly enumerated by the program. -/
namespace WM.Route.Refine
open Cut Finset

abbrev Owners := ℕ → ℕ
abbrev Notice := ℕ × ℕ × List ℕ
def names (X : Verts) (r : Owners) := X.image r
def fiber (X : Verts) (r : Owners) (i : ℕ) := X.filter (fun v => r v = i)
def count (X : Verts) (r : Owners) : Mass := fun i => (fiber X r i).card
def redirect (r : Owners) (y : ℕ) (S : Verts) : Owners := fun v => if v ∈ S then y else r v
def moved (e : Notice) := e.2.2.toFinset
def refines (X : Verts) (r q : Owners) := ∀ u ∈ X, ∀ v ∈ X, q u = q v → r u = r v

structure Change (X : Verts) (n : ℕ) (r : Owners) (e : Notice) (q : Owners) : Prop where
  fit : e.2.1 < 2^n
  new : e.2.1 ∉ names X r
  distinct : e.2.2.Nodup
  nonempty : (moved e).Nonempty
  sub : moved e ⊆ fiber X r e.1
  light : 2*(moved e).card ≤ count X r e.1
  eq : ∀ v ∈ X, q v = redirect r e.2.1 (moved e) v

inductive Trace (X : Verts) (n : ℕ) : Owners → List Notice → Owners → Prop
  | nil {r q} (he : ∀ v ∈ X, q v = r v) : Trace X n r [] q
  | cons {r s q e l} (he : Change X n r e s) (ht : Trace X n s l q) : Trace X n r (e::l) q

variable {X S : Verts} {n v u i j : ℕ} {r s q : Owners} {e : Notice} {l k : List Notice}

@[simp] theorem mem_names : i ∈ names X r ↔ ∃ v ∈ X, r v = i := mem_image
@[simp] theorem mem_fiber : v ∈ fiber X r i ↔ v ∈ X ∧ r v = i := mem_filter
theorem name (r : Owners) (hv : v ∈ X) : r v ∈ names X r := mem_image_of_mem _ hv
theorem inside (r : Owners) (hv : v ∈ X) : v ∈ fiber X r (r v) := mem_filter.mpr ⟨hv,rfl⟩
theorem fiber_sub (X : Verts) (r : Owners) (i : ℕ) : fiber X r i ⊆ X := filter_subset _ _
theorem count_pos (hi : i ∈ names X r) : 0 < count X r i := by
  obtain ⟨v,hv,rfl⟩ := mem_names.mp hi
  exact card_pos.mpr ⟨_,inside _ hv⟩
theorem names_size (X : Verts) (r : Owners) : (names X r).card ≤ X.card := card_image_le

theorem same_names (he : ∀ v ∈ X, q v = r v) : names X q = names X r := image_congr he
theorem same_fiber (he : ∀ v ∈ X, q v = r v) (i : ℕ) : fiber X q i = fiber X r i :=
  filter_congr (fun v hv => by rw [he v hv])

theorem refines.trans (hr : refines X r s) (hs : refines X s q) : refines X r q :=
  fun u hu v hv h => hr _ hu _ hv (hs u hu v hv h)
theorem refines.subset (hr : refines X r q) (hv : v ∈ X) : fiber X q (q v) ⊆ fiber X r (r v) :=
  fun _ hu => mem_fiber.mpr ⟨(mem_fiber.mp hu).1,hr _ (mem_fiber.mp hu).1 _ hv (mem_fiber.mp hu).2⟩

namespace Change
variable (h : Change X n r e q)
include h
theorem subX : moved e ⊆ X := h.sub.trans (fiber_sub _ _ _)
theorem source (hv : v ∈ moved e) : r v = e.1 := (mem_fiber.mp (h.sub hv)).2
theorem ne (hv : v ∈ X) : r v ≠ e.2.1 := fun he => h.new (he ▸ name r hv)
theorem old : e.1 ∈ names X r := by
  obtain ⟨v,hv⟩ := h.nonempty
  exact mem_names.mpr ⟨v,h.subX hv,h.source hv⟩
theorem diff : e.1 ≠ e.2.1 := fun he => h.new (he ▸ h.old)
theorem target (hv : v ∈ moved e) : q v = e.2.1 := by rw [h.eq v (h.subX hv),redirect,if_pos hv]
theorem keep (hv : v ∈ X) (hs : v ∉ moved e) : q v = r v := by rw [h.eq v hv,redirect,if_neg hs]
theorem fresh : fiber X q e.2.1 = moved e := by
  ext v
  rw [mem_fiber]
  exact ⟨fun ⟨hv,he⟩ => by
    by_contra hx
    exact h.ne hv ((h.keep hv hx).symm.trans he),fun hv => ⟨h.subX hv,h.target hv⟩⟩
theorem apart (hi : i ≠ e.2.1) : fiber X q i = fiber X r i \ moved e := by
  ext v; rw [mem_fiber,mem_sdiff,mem_fiber]
  by_cases hv : v ∈ X
  · by_cases hs : v ∈ moved e
    · simp [h.target hs,hi.symm,hs]
    · simp [h.keep hv hs,hs]
  · simp [hv]
theorem remain : fiber X q e.1 = fiber X r e.1 \ moved e := h.apart h.diff
theorem other (hi : i ≠ e.1) (hj : i ≠ e.2.1) : fiber X q i = fiber X r i := by
  rw [h.apart hj,sdiff_eq_self_of_disjoint]
  exact disjoint_left.mpr fun v hv hs => hi ((mem_fiber.mp hv).2.symm.trans (h.source hs))
theorem split_count : count X q e.1+(moved e).card = count X r e.1 := by
  rw [count,h.remain]; exact card_sdiff_add_card_eq_card h.sub
theorem growing : names X q = insert e.2.1 (names X r) := by
  ext i
  rw [mem_insert]
  by_cases hj : i=e.2.1
  · obtain ⟨v,hv⟩ := h.nonempty
    subst i; exact iff_of_true (mem_names.mpr ⟨v,h.subX hv,h.target hv⟩) (Or.inl rfl)
  rw [or_iff_right hj]
  have hh (r : Owners) : i ∈ names X r ↔ 0 < count X r i := by
    refine ⟨fun hi => count_pos hi,fun hi => ?_⟩
    obtain ⟨v,hv⟩ := card_pos.mp hi
    exact mem_names.mpr ⟨v,mem_fiber.mp hv⟩
  by_cases hi : i=e.1
  · subst i; refine iff_of_true ((hh q).mpr ?_) h.old
    have := h.split_count; have := h.light; have := card_pos.mpr h.nonempty; omega
  rw [hh,hh,count,count,h.other hi hj]
theorem finer : refines X r q := by
  intro u hu v hv he
  by_cases h1 : u ∈ moved e <;> by_cases h2 : v ∈ moved e
  · rw [h.source h1,h.source h2]
  · exact False.elim (h.ne hv ((h.keep hv h2).symm.trans (he.symm.trans (h.target h1))))
  · exact False.elim (h.ne hu ((h.keep hu h1).symm.trans (he.trans (h.target h2))))
  · rwa [h.keep hu h1,h.keep hv h2] at he
end Change

end WM.Route.Refine
