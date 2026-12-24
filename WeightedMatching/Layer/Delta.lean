import WeightedMatching.Layer.Boundary

/-! Set algebra for an edit. Real edges untouched by the event
keep their copy identifiers and their projected endpoints. -/
namespace WM.Layer
open Finset Route.Refine Route.Cut
open Route (Verts)
noncomputable section
variable {G : Model} {H F A U B : SetE} {r q s t : Owners} {V W : Verts}
  {e f : Arc} {v j i : ℕ} {l k : List Route.Edge}

def region (G : Model) (r s : Owners) (i : ℕ) := fiber (names G.X r) s i
def subgraph (G : Model) (r s : Owners) (H : SetE) (i : ℕ) :=
  inward H r (region G r s i)
def localUnits (G : Model) (r s : Owners) (H : SetE) (i : ℕ) :=
  G.units r (subgraph G r s H i)
theorem region_mem (h : v ∈ G.X) (r s : Owners) (i : ℕ) :
    r v ∈ region G r s i ↔ s (r v)=i := by simp [region,name r h]
theorem graph_sub (G : Model) (r s : Owners) (H : SetE) (i : ℕ) : subgraph G r s H i ⊆ H :=
  inward_sub .. 
theorem graph_mem (h : e ∈ G.E) (H : SetE) (r s : Owners) (i : ℕ) :
    e ∈ subgraph G r s H i ↔ e ∈ H ∧ r (L e) ≠ r (R e) ∧ s (r (L e))=i ∧ s (r (R e))=i := by
  rw [subgraph,mem_inward,mem_active,region_mem (G.ends _ h).1,region_mem (G.ends _ h).2,and_assoc]
theorem graph_mono (G : Model) (r s : Owners) (i : ℕ) (h : F ⊆ H) :
    subgraph G r s F i ⊆ subgraph G r s H i :=
  filter_subset_filter _ (filter_subset_filter _ h)

theorem local_eq (G : Model) (H : SetE) (r s : Owners) (i : ℕ) :
    induced (G.world r H).J (region G r s i)=localUnits G r s H i := G.induced_eq .. 
theorem local_fit (h : H ⊆ G.E) (r s : Owners) (i : ℕ) :
    Route.Journal.Fit G.a.n (induced (G.world r H).J (region G r s i)) := by
  rw [local_eq]
  exact Model.unit_fit ((graph_sub ..).trans h) r

theorem local_disjoint (h : H ⊆ G.E) (hf : F ⊆ G.E) (hd : Disjoint H F) (r s q t : Owners) (i : ℕ) :
    Disjoint (localUnits G r s H i) (localUnits G q t F i) :=
  Model.units_disjoint ((graph_sub ..).trans h) ((graph_sub ..).trans hf)
    (hd.mono (graph_sub ..) (graph_sub ..)) r q
theorem local_union (G : Model) (H F : SetE) (r s : Owners) (i : ℕ) :
    localUnits G r s (H ∪ F) i=localUnits G r s H i ∪ localUnits G r s F i := by
  simp only [localUnits,subgraph,inward,active,filter_union,G.units_union]
theorem local_sdiff (h : H ⊆ G.E) (hf : F ⊆ H) (r s : Owners) (i : ℕ) :
    localUnits G r s H i \ localUnits G r s F i=localUnits G r s (H \ F) i := by
  have he := local_union G (H \ F) F r s i
  rw [sdiff_union_of_subset hf] at he
  rw [he]
  have hd := local_disjoint ((sdiff_subset : H \ F ⊆ H).trans h) (hf.trans h) sdiff_disjoint r s r s i
  ext b
  simp only [mem_sdiff,mem_union]; exact ⟨fun ⟨ha,hb⟩ => ha.resolve_right hb, fun h => ⟨.inl h,disjoint_left.mp hd h⟩⟩

theorem local_same (h : H ⊆ G.E) (he : ∀ v ∈ G.X, t (q v)=s (r v))
    (hm : ∀ e ∈ H, q (L e)=r (L e) ∧ q (R e)=r (R e)) (i : ℕ) :
    localUnits G r s H i = localUnits G q t H i := by
  have hh : subgraph G r s H i=subgraph G q t H i := by
    ext e
    by_cases hv : e ∈ H
    · obtain ⟨hu,hw⟩ := G.ends _ (h hv)
      rw [graph_mem (h hv),graph_mem (h hv),he _ hu,he _ hw,(hm _ hv).1,(hm _ hv).2]
    · exact iff_of_false (fun ha => hv (graph_sub _ _ _ _ _ ha)) (fun ha => hv (graph_sub _ _ _ _ _ ha))
  rw [localUnits,localUnits,hh,Model.units,Model.units]
  refine biUnion_congr rfl fun e h' => ?_
  obtain ⟨hu,hw⟩ := hm e (graph_sub _ _ _ _ _ h')
  rw [show G.unit r e = G.unit q e by funext j; simp [Model.unit,hu,hw]]

theorem not_here (h : H ⊆ G.E) (hno : ∀ e ∈ H, s (r (L e)) ≠ i ∨ s (r (R e)) ≠ i) :
    localUnits G r s H i=∅ := by
  refine eq_empty_of_forall_notMem fun b hb => ?_
  obtain ⟨e,he,_⟩ := Model.mem_units.mp hb
  have hh := graph_sub _ _ _ _ _ he
  obtain ⟨_,_,hx,hy⟩ := (graph_mem (h hh) _ _ _ _).mp he
  exact (hno e hh).elim (fun h => h hx) (fun h => h hy)

structure Delta (G : Model) (H : SetE) (r s : Owners) (U : SetE) (q t : Owners)
    (i : ℕ) (A B : SetE) : Prop where
  old : H ⊆ G.E
  new : U ⊆ G.E
  left : A ⊆ H
  right : B ⊆ U
  rest : H \ A = U \ B
  same : ∀ v ∈ G.X, t (q v)=s (r v)
  unchanged : ∀ e ∈ H \ A, q (L e)=r (L e) ∧ q (R e)=r (R e)
  touched : ∀ e ∈ A, s (r (L e))=i ∨ s (r (R e))=i
  reached : ∀ e ∈ B, t (q (L e))=i ∨ t (q (R e))=i

end
end WM.Layer
