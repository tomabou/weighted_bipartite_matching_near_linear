import WeightedMatching.Layer.Delta
namespace WM.Layer
open Finset Route.Refine Route.Cut
open Route (Verts)
open Route.Patch (need Extension Plan Transition Batch NewPoint)
noncomputable section
variable {G : Model} {H F A U B : SetE} {r q s t : Owners} {V W : Verts}
  {e f : Arc} {v j i : ℕ} {l k : List Route.Edge} {o : Option NewPoint}

structure ListOf (G : Model) (r s : Owners) (i : ℕ) (H : SetE) (l : List Route.Edge) : Prop where
  nodup : l.Nodup
  eq : l.toFinset = localUnits G r s H i

theorem ListOf.size (h : ListOf G r s i H l) (hf : H ⊆ G.E) :
    l.length=mass (subgraph G r s H i) G.copies := by
  rw [← List.toFinset_card_of_nodup h.nodup,h.eq,localUnits,Model.units_size ((graph_sub ..).trans hf)]
theorem ListOf.le (h : ListOf G r s i H l) (hf : H ⊆ G.E) :
    l.length ≤ mass (active H r) G.copies :=
  (h.size hf).trans_le (mass_mono _ (filter_subset ..))
theorem list_empty (G : Model) (r s : Owners) (i : ℕ) : ListOf G r s i ∅ [] :=
  ⟨by simp,by simp [localUnits,subgraph,inward,active,Model.units]⟩

def Smaller (G : Model) (H : SetE) (r s : Owners) (U : SetE) (q t : Owners) :=
  ∀ v ∈ names G.X r, need G.a (G.world q U) (region G q t (s v)) v ≤
    need G.a (G.world r H) (region G r s (s v)) v

namespace Delta
variable (h : Delta G H r s U q t i A B)
include h
theorem untouched (j : ℕ) :
    localUnits G r s H j \ localUnits G r s A j = localUnits G q t (U \ B) j := by
  rw [local_sdiff h.old h.left,local_same (sdiff_subset.trans h.old) h.same h.unchanged,h.rest]
theorem other (hj : j ≠ i) :
    induced (G.world q U).J (region G q t j) = induced (G.world r H).J (region G r s j) := by
  have ha : localUnits G r s A j=∅ := by
    refine not_here (h.left.trans h.old) fun e he => ?_
    rcases h.touched e he with hx|hx
    · exact .inl (hx ▸ hj.symm)
    · exact .inr (hx ▸ hj.symm)
  have hb : localUnits G q t B j=∅ := by
    refine not_here (h.right.trans h.new) fun e he => ?_
    rcases h.reached e he with hx|hx
    · exact .inl (hx ▸ hj.symm)
    · exact .inr (hx ▸ hj.symm)
  have hh := h.untouched j
  rw [ha,sdiff_empty] at hh
  rw [local_eq,local_eq,hh]
  have he := local_union G (U \ B) B q t j
  rwa [sdiff_union_of_subset h.right,hb,union_empty] at he
theorem plan (hl : ListOf G r s i A l) (hk : ListOf G q t i B k)
    (he : Extension G.a (G.world r H) (region G r s i) (G.world q U) (region G q t i) o)
    (hs : Smaller G H r s U q t) :
    Plan G.a (G.world r H) (region G r s i) (G.world q U) (region G q t i) (o,l,k) := by
  refine ⟨he,?_,hl.nodup,hk.nodup,?_,?_,?_,local_fit h.new q t i⟩
  · intro v hv
    obtain ⟨hv,hi⟩ := mem_fiber.mp hv
    exact hi ▸ hs v hv
  · rw [local_eq]; change l.toFinset ⊆ _
    rw [hl.eq]; exact G.units_mono r (graph_mono _ _ _ _ h.left)
  · simp only [local_eq,hl.eq,hk.eq,h.untouched,← local_union,sdiff_union_of_subset h.right]
  · simp only [local_eq,hl.eq,hk.eq,h.untouched]
    exact local_disjoint (sdiff_subset.trans h.new) (h.right.trans h.new) sdiff_disjoint q t q t i
theorem transfer (hl : ListOf G r s i A l) (hk : ListOf G q t i B k)
    (he : Extension G.a (G.world r H) (region G r s i) (G.world q U) (region G q t i) o)
    (hs : Smaller G H r s U q t) (hi : i ∈ names (names G.X r) s)
    (hr : ∀ d, LabelsOK G.a.n (names G.X r) s d →
      LabelsOK G.a.n (names G.X q) t (Route.Patch.label G.a.n d i o))
    (hf : ∀ j, j ≠ i → region G q t j=region G r s j ∧
      ∀ v ∈ region G r s j, count G.X q v=count G.X r v) :
    Transition G.a (G.world r H) s (G.world q U) t i (o,l,k) :=
  ⟨rfl,hi,h.same,hr,h.plan hl hk he hs,hs,fun j hj => ⟨(hf j hj).1,h.other hj,(hf j hj).2⟩⟩
end Delta

end
end WM.Layer
