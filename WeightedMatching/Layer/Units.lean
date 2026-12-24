import WeightedMatching.Layer.Base
namespace WM.Layer
open Finset Route.Refine Route.Cut
open Route (Verts)
noncomputable section

variable {G : Model} {H F : SetE} {r q s : Owners} {S V : Verts} {e f : Arc} {v j i : ℕ}
  {b : Route.Edge} {p : Arc → ℕ}

namespace Model
theorem units_mono (G : Model) (r : Owners) (h : F ⊆ H) : G.units r F ⊆ G.units r H := by
  intro b hb
  obtain ⟨e,he,h'⟩ := mem_units.mp hb
  exact mem_units.mpr ⟨e,h he,h'⟩
theorem units_disjoint (h : H ⊆ G.E) (hf : F ⊆ G.E) (hd : Disjoint H F) (r q : Owners) :
    Disjoint (G.units r H) (G.units q F) := by
  refine disjoint_left.mpr fun b hb hc => ?_
  obtain ⟨e,he,i,hi,rfl⟩ := mem_units.mp hb
  obtain ⟨f,hm,j,hj,heq⟩ := mem_units.mp hc
  have := (unique (hf hm) (h he) hj hi (congrArg Prod.fst heq)).1
  exact disjoint_left.mp hd he (this ▸ hm)
theorem units_union (G : Model) (r : Owners) (H F : SetE) :
    G.units r (H ∪ F)=G.units r H ∪ G.units r F := by
  ext b; simp only [mem_union,mem_units]; grind
theorem units_sum {M : Type} [AddCommMonoid M] (h : H ⊆ G.E) (r : Owners) (g : Route.Edge → M) :
    ∑ b ∈ G.units r H, g b = ∑ e ∈ H, ∑ j ∈ range (G.copies e), g (G.unit r e j) := by
  unfold units
  rw [sum_biUnion]
  · refine sum_congr rfl fun e he => sum_image ?_
    intro i hi j hj hi'
    exact (unique (h he) (h he) (mem_range.mp hi) (mem_range.mp hj) (congrArg Prod.fst hi')).2
  · intro e he f hf hne
    refine disjoint_left.mpr fun b hb hc => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    obtain ⟨j,hj,hb⟩ := mem_image.mp hc
    exact hne (unique (h hf) (h he) (mem_range.mp hj) (mem_range.mp hi) (congrArg Prod.fst hb)).1.symm
theorem units_size (h : H ⊆ G.E) (r : Owners) : (G.units r H).card=mass H G.copies := by
  simpa [mass] using units_sum h r (fun _ => (1:ℕ))
theorem degree_units (h : H ⊆ G.E) (r : Owners) (v : ℕ) :
    Route.Cut.degree (G.units r H) v=degree H G.copies r v := by
  rw [Route.Shard.degree_eq,units_sum h r]
  refine sum_congr rfl fun e _ => ?_
  change (∑ _ ∈ range (G.copies e), hits r e v) = G.copies e * hits r e v
  rw [sum_const,card_range,smul_eq_mul]
theorem units_filter (G : Model) (r : Owners) (H : SetE) (p : ℕ → ℕ → Prop) [DecidableRel p] :
    ((G.units r H).filter fun b => p b.2.1 b.2.2) =
      G.units r (H.filter fun e => p (r (L e)) (r (R e))) := by
  ext b; simp only [mem_filter,mem_units]
  constructor
  · rintro ⟨⟨e,h,i,hi,rfl⟩,hp⟩; exact ⟨e,⟨h,hp⟩,i,hi,rfl⟩
  · rintro ⟨e,⟨h,hp⟩,i,hi,rfl⟩; exact ⟨⟨e,h,i,hi,rfl⟩,hp⟩
theorem induced_eq (G : Model) (r : Owners) (H : SetE) (V : Verts) :
    induced (G.world r H).J V=G.units r (inward H r V) :=
  G.units_filter r (active H r) (fun x y => x ∈ V ∧ y ∈ V)
theorem outside_eq (G : Model) (H : SetE) (r s : Owners) :
    Pricing.outside (G.world r H).J s=G.units r (active H (s ∘ r)) := by
  rw [Pricing.outside,world]; dsimp only
  rw [G.units_filter r _ (fun x y => s x ≠ s y)]
  refine congrArg (G.units r) ?_
  ext e; simp only [mem_filter,mem_active,Function.comp_apply]; grind

theorem world_closed (h : H ⊆ G.E) (r : Owners) :
    Closed (G.world r H).V (G.world r H).J := by
  intro b hb
  obtain ⟨e,he,i,_,rfl⟩ := mem_units.mp hb
  obtain ⟨ha,hb⟩ := G.ends _ (h (active_sub _ _ he))
  exact ⟨name r ha,name r hb⟩

theorem sized (h : H ⊆ G.E) (ht : Route.Tally.Fit G.a.n (names G.X r)) :
    Route.Block.Sized G.a (G.world r H) := by
  refine ⟨G.size,ht,?_,world_closed h r⟩
  intro v _
  change (fiber G.X r v).card ≤ G.a.θ*volume G.weight (fiber G.X r v)
  apply le_trans _ (Nat.le_mul_of_pos_left _ G.a.ok.factor)
  rw [← volume_unit]; exact sum_le_sum fun _ _ => Nat.le_add_right _ _
end Model
end
end WM.Layer
