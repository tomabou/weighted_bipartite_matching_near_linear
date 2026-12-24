import WeightedMatching.Game.Gain

namespace WM.Route.Game
open Finset
open Greedy (Pair)

def count (V A : Verts) := (V ∩ A).card
def side (V A : Verts) := min (count V A) (V \ A).card
def Expansion (V : Verts) (l : Links) (g : ℕ) := ∀ A, side V A ≤ g*cost l A
def hits (l : List ℕ) (A : Verts) := (l.filter (fun i => decide (i ∈ A))).length

variable {V A B C : Verts} {a : List ℕ} {p : Pair} {l m : Links} {n k : ℕ}

theorem count_sub (V A : Verts) : (V \ A).card + count V A = V.card :=
  card_sdiff_add_card_inter _ _

theorem count_mono (h : V ⊆ B) (A : Verts) : count V A ≤ count B A :=
  card_le_card fun _ ha => mem_inter.mpr ⟨h (mem_inter.mp ha).1,(mem_inter.mp ha).2⟩

theorem count_union (h : Disjoint A B) (C : Verts) :
    count (A ∪ B) C = count A C + count B C := by
  unfold count
  rw [union_inter_distrib_right,card_union_of_disjoint
    (Disjoint.mono inter_subset_left inter_subset_left h)]

theorem count_compl (h : B ⊆ V) (A : Verts) : count B (V \ A) = (B \ A).card := by
  unfold count
  rw [← inter_sdiff_assoc,inter_eq_left.mpr h]

theorem count_decomp (h : A ⊆ V) (C : Verts) :
    count (V \ A) C + count A C = count V C :=
  (count_union sdiff_disjoint C).symm.trans (by rw [sdiff_union_of_subset h])

theorem side_le (A B : Verts) : side A B ≤ count A B := min_le_left _ _

theorem count_eq_hits (h : a.Nodup) (A : Verts) : count a.toFinset A = hits a A := by
  rw [count,hits,← List.toFinset_card_of_nodup (h.filter _),List.toFinset_filter]
  congr 1; ext i; simp

theorem hits_perm {a b : List ℕ} (h : a.Perm b) (A : Verts) : hits a A = hits b A :=
  (h.filter _).length_eq

theorem hits_cons (i : ℕ) (l : List ℕ) (A : Verts) :
    hits (i::l) A = (if i ∈ A then 1 else 0) + hits l A := by
  by_cases hi : i ∈ A <;> simp [hits,hi,add_comm]

theorem hits_cost (m : Links) (A : Verts) :
    hits (m.map Prod.fst) A ≤ hits (m.map Prod.snd) A + cost m A ∧
    hits (m.map Prod.snd) A ≤ hits (m.map Prod.fst) A + cost m A := by
  induction m with
  | nil => simp [hits,cost]
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,hits_cons,hits_cons,cost_cons]
    by_cases h : a.1 ∈ A <;> by_cases g : a.2 ∈ A <;> simp [cross,h,g] <;> omega

theorem Response.gap (h : Response p m) (hs : Split V p) (A : Verts) :
    count p.1.toFinset A ≤ count p.2.toFinset A + cost m A ∧
    count p.2.toFinset A ≤ count p.1.toFinset A + cost m A := by
  obtain ⟨hl,hr,_⟩ := List.nodup_append.mp hs.nodup
  rw [count_eq_hits hl,count_eq_hits hr,← hits_perm h.left,← hits_perm h.right]
  exact hits_cost _ _

theorem Response.forced (h : Response p m) (hs : Split V p) (ha : A ⊆ p.1.toFinset) :
    A.card ≤ cost m A := by
  have hh := (h.gap hs A).1
  have hd := Disjoint.mono_right ha hs.disjoint.symm
  simpa [count,inter_eq_right.mpr ha,disjoint_iff_inter_eq_empty.mp hd] using hh

theorem Response.outside (h : Response p m) (hs : Split V p) (ha : A ⊆ p.1.toFinset)
    (S : Verts) : count A S ≤ count (V \ A) S + cost m S := by
  have hh : p.2.toFinset ⊆ V \ A := by
    intro v hv
    exact mem_sdiff.mpr ⟨(hs.mem v).mpr (.inr (List.mem_toFinset.mp hv)),
      fun hm => disjoint_left.mp hs.disjoint (ha hm) hv⟩
  exact (count_mono ha S).trans ((h.gap hs S).1.trans (Nat.add_le_add_right (count_mono hh _) _))

theorem Expansion.add (h : Expansion V l n) (m : Links) : Expansion V (m++l) n :=
  fun A => (h A).trans (Nat.mul_le_mul_left _ (by rw [cost_append]; omega))

theorem expansion_of_smaller {U : Verts} (hl : Inside V l) (hu : U ⊆ V)
    (h : ∀ A : Verts, count U A ≤ (U \ A).card → count V A ≤ n*cost l A) :
    Expansion V l n := by
  intro A
  by_cases he : count U A ≤ (U \ A).card
  · exact (side_le _ _).trans (h _ he)
  · have hh := count_compl hu A
    have hm := count_sub U (V \ A)
    have hn := count_sub U A
    have ht := h (V \ A) (by omega)
    rw [count_compl Subset.rfl,cost_compl hl] at ht
    exact (min_le_right _ _).trans ht

end WM.Route.Game
