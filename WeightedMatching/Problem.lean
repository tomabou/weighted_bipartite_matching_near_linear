import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# A numbered edge-list model

Every edge record consists of a unique input number, the left and right
endpoints, and a weight. Parallel edges keep their own numbers.
A matching is represented by a list of original records. Its order has no
effect on admissibility or score. Neither side is assumed to be nonempty.
-/
namespace WM

abbrev Edge (W : Type) := ℕ × ℕ × ℕ × W
abbrev Edges (W : Type) := List (Edge W)
abbrev Input (W : Type) := (ℕ × ℕ) × Edges W

variable {W : Type}

def number (e : Edge W) := e.1
def src (e : Edge W) := e.2.1
def dst (e : Edge W) := e.2.2.1
def wt (e : Edge W) := e.2.2.2

structure Instance (W : Type) where
  l : ℕ
  r : ℕ
  edges : Edges W
  numbered : (edges.map number).Nodup
  bounds : ∀ e ∈ edges, src e < l ∧ dst e < r

namespace Instance

def input (G : Instance W) : Input W := ((G.l, G.r), G.edges)
def n (G : Instance W) := G.l + G.r
def m (G : Instance W) := G.edges.length
/-- The number of pairs is bounded by the smaller side and the edge count. -/
def cap (G : Instance W) := min G.m (min G.l G.r)

theorem nodup (G : Instance W) : G.edges.Nodup := G.numbered.of_map number

end Instance

/-- The records are drawn from the original input, with neither endpoint
used twice. In particular there are no duplicate records. -/
structure Matching (E M : Edges W) : Prop where
  sub : M ⊆ E
  left : (M.map src).Nodup
  right : (M.map dst).Nodup

/-- Both vertex sets, including the isolated vertices, must be covered. -/
structure Perfect (G : Instance W) (M : Edges W) : Prop extends Matching G.edges M where
  coverL : ∀ u < G.l, u ∈ M.map src
  coverR : ∀ v < G.r, v ∈ M.map dst

def total [AddCommMonoid W] (w : Edge W → W) (M : Edges W) := (M.map w).sum

def Best [AddCommMonoid W] [LE W] (E : Edges W) (w : Edge W → W) (M : Edges W) : Prop :=
  Matching E M ∧ ∀ P, Matching E P → total w P ≤ total w M

def Cheapest [AddCommMonoid W] [LE W] (G : Instance W) (M : Edges W) : Prop :=
  Perfect G M ∧ ∀ P, Perfect G P → total wt M ≤ total wt P

def PerfectAnswer [AddCommMonoid W] [LE W] (G : Instance W) (a : Option (Edges W)) : Prop :=
  (a = none ↔ ¬ ∃ M, Perfect G M) ∧ ∀ M, a = some M → Cheapest G M

variable {E M P : Edges W} {G : Instance W} {e f : Edge W}

namespace Matching

theorem nil (E : Edges W) : Matching E [] := ⟨List.nil_subset _, by simp, by simp⟩

theorem nodup (h : Matching E M) : M.Nodup := h.left.of_map src

theorem numbered (h : Matching G.edges M) : (M.map number).Nodup :=
  List.Nodup.map_on (fun _ ha _ hb he =>
    List.inj_on_of_nodup_map G.numbered (h.sub ha) (h.sub hb) he) h.nodup

theorem length_le_edges (h : Matching E M) : M.length ≤ E.length :=
  (h.nodup.subperm h.sub).length_le

theorem src_unique (h : Matching E M) (he : e ∈ M) (hf : f ∈ M) (heq : src e = src f) :
    e = f := List.inj_on_of_nodup_map h.left he hf heq

theorem dst_unique (h : Matching E M) (he : e ∈ M) (hf : f ∈ M) (heq : dst e = dst f) :
    e = f := List.inj_on_of_nodup_map h.right he hf heq

theorem filter (h : Matching E M) (p : Edge W → Bool) : Matching E (M.filter p) :=
  ⟨List.Subset.trans (List.filter_sublist.subset) h.sub,
    h.left.sublist (List.filter_sublist.map _),
    h.right.sublist (List.filter_sublist.map _)⟩

theorem cons (h : Matching E M) (he : e ∈ E) (hl : src e ∉ M.map src)
    (hr : dst e ∉ M.map dst) : Matching E (e :: M) :=
  ⟨List.cons_subset.mpr ⟨he, h.sub⟩, List.nodup_cons.mpr ⟨hl,h.left⟩,
    List.nodup_cons.mpr ⟨hr,h.right⟩⟩

theorem left_subset (h : Matching G.edges M) :
    (M.map src).toFinset ⊆ Finset.range G.l := by
  intro u hu
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  exact Finset.mem_range.mpr (G.bounds a (h.sub ha)).1

theorem right_subset (h : Matching G.edges M) :
    (M.map dst).toFinset ⊆ Finset.range G.r := by
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact Finset.mem_range.mpr (G.bounds a (h.sub ha)).2

theorem length_le_cap (h : Matching G.edges M) : M.length ≤ G.cap := by
  have hl := Finset.card_le_card h.left_subset
  have hr := Finset.card_le_card h.right_subset
  rw [List.toFinset_card_of_nodup h.left, List.length_map, Finset.card_range] at hl
  rw [List.toFinset_card_of_nodup h.right, List.length_map, Finset.card_range] at hr
  exact le_min h.length_le_edges (le_min hl hr)

theorem perfect_iff (h : Matching G.edges M) :
    Perfect G M ↔ M.length = G.l ∧ M.length = G.r := by
  have hl := List.toFinset_card_of_nodup h.left
  have hr := List.toFinset_card_of_nodup h.right
  rw [List.length_map] at hl hr
  constructor
  · intro p
    have el : (M.map src).toFinset = Finset.range G.l :=
      Finset.Subset.antisymm h.left_subset (fun u hu =>
        List.mem_toFinset.mpr (p.coverL u (Finset.mem_range.mp hu)))
    have er : (M.map dst).toFinset = Finset.range G.r :=
      Finset.Subset.antisymm h.right_subset (fun v hv =>
        List.mem_toFinset.mpr (p.coverR v (Finset.mem_range.mp hv)))
    rw [el, Finset.card_range] at hl
    rw [er, Finset.card_range] at hr
    exact ⟨hl.symm,hr.symm⟩
  · rintro ⟨hl',hr'⟩
    have el := Finset.eq_of_subset_of_card_le h.left_subset (by
      rw [Finset.card_range, hl, hl'])
    have er := Finset.eq_of_subset_of_card_le h.right_subset (by
      rw [Finset.card_range, hr, hr'])
    exact ⟨h, fun u hu => List.mem_toFinset.mp (el.symm ▸ Finset.mem_range.mpr hu),
      fun v hv => List.mem_toFinset.mp (er.symm ▸ Finset.mem_range.mpr hv)⟩

end Matching

theorem src_mem (he : e ∈ M) : src e ∈ M.map src := List.mem_map_of_mem he
theorem dst_mem (he : e ∈ M) : dst e ∈ M.map dst := List.mem_map_of_mem he

end WM
