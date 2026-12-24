import WeightedMatching.Save.Insert
namespace WM.Save
open Route.Refine Route.Cut Finset
open Route (Verts)
open Layer (Base SetE)
noncomputable section

variable {B : Base} {H : SetE} {X Z : Verts} {k n N i j v : ℕ}
  {r q : Owners} {b : Notice} {a : Slot} {c : Cache}

theorem Fits.split (h : Fits B k H Z r i a) (hz : Z ⊆ B.X) (hc : Change B.X n r b q)
    (hl : lit Z r i ↔ lit Z q i)
    (he : lit Z r i → fiber B.X q i=fiber B.X r i) :
    Fits B k H Z q i a := by
  refine ⟨h.sub,fun v hv => (hc.finer.subset (h.sub hv)).trans (h.full v hv),?_,
    fun hm => h.none (mt hl.mp hm),h.bound,fun hm => ?_⟩
  · intro v hv hm
    obtain ⟨u,hu,hq⟩ := lit_iff.mp hm
    exact h.free v hv (lit_iff.mpr ⟨u,hu,hc.finer _ (hz hu) _ (h.sub hv) hq⟩)
  · rw [memory,he (hl.mpr hm)]; exact h.lower (hl.mpr hm)

theorem split_outside (h : Valid B k H Z r c) (hz : Z ⊆ B.X) (hc : Change B.X n r b q) :
    Outside B k H Z Z r q c b.1 b.2.1 := by
  refine ⟨fun v hi hj => (h.rows _).split hz hc (Split.same hc hz hi hj).symm
    (fun _ => hc.other hi hj),?_,fun v hi hj => (Split.same hc hz hi hj).symm⟩
  intro v hi hj; rw [Tight,cut,hc.other hi hj]; exact h.tight _

theorem peelable (h : Shape B k H Z r c) (hc : Change B.X n r b q)
    (hl : lit Z r b.1) : DisjointFrom c (moved b) :=
  fun i => disjoint_left.mpr fun _ hv hm => (h.rows i).free _ hv ((hc.source hm).symm ▸ hl)

theorem peeled (h : Valid B k H Z r c) (hz : Z ⊆ B.X) (hc : Change B.X n r b q)
    (hl : lit Z r b.1) (hu : ¬ (carried Z b).Nonempty) :
    Shape B k H Z q (change c (peel b)) := by
  have he : names Z q=names Z r := same_names (Split.no_move hc hz hu)
  have hn : ¬lit Z q b.2.1 := by rw [lit,he]; exact Split.new hc hz
  have hv := h.rows b.1
  have ha := peelable h.toShape hc hl
  rw [peel_eq]
  constructor
  · intro i
    by_cases hi : i=b.1
    · subst i; rw [Function.update_self]
      refine ⟨union_subset hv.sub hc.subX,?_,?_,?_,hv.bound,fun _ => ?_⟩
      · intro v hm
        rcases mem_union.mp hm with hm|hm
        · exact (hc.finer.subset (hv.sub hm)).trans
            ((hv.full _ hm).trans subset_union_left)
        · rw [hc.target hm,hc.fresh]; exact subset_union_right
      · intro v hm
        rcases mem_union.mp hm with hm|hm
        · intro ht
          obtain ⟨u,hu,hq⟩ := lit_iff.mp ht
          exact hv.free _ hm (lit_iff.mpr ⟨u,hu,hc.finer _ (hz hu) _ (hv.sub hm) hq⟩)
        · rw [hc.target hm]; exact hn
      · intro hm; rw [lit,he] at hm; exact False.elim (hm hl)
      · have ht : (fiber B.X r b.1 \ moved b) ∪ ((c b.1).1 ∪ moved b) =
            fiber B.X r b.1 ∪ (c b.1).1 := by
          rw [union_comm _ (moved b),← union_assoc,sdiff_union_of_subset hc.sub]
        rw [memory,hc.remain,ht]; exact hv.lower hl
    · rw [Function.update_of_ne hi]
      refine (h.rows _).split hz hc (by rw [lit,lit,he]) (fun h' => hc.other hi ?_)
      rintro rfl; exact Split.new hc hz h'
  · intro i j hij
    by_cases hi : i=b.1
    · subst i; rw [Function.update_self,Function.update_of_ne hij.symm]
      exact disjoint_union_left.mpr ⟨h.sep _ _ hij,(ha j).symm⟩
    rw [Function.update_of_ne hi]
    by_cases hj : j=b.1
    · subst j; rw [Function.update_self]
      exact disjoint_union_right.mpr ⟨h.sep _ _ hij,ha i⟩
    rw [Function.update_of_ne hj]; exact h.sep _ _ hij

end
end WM.Save
