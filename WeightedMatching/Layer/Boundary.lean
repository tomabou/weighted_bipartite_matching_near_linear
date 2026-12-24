import WeightedMatching.Layer.Units

namespace WM.Layer
open Finset Route.Refine Route.Cut
open Route (Verts Block.World)
noncomputable section
variable {z : Route.Block.World} {G : Model} {H F : SetE} {r q s : Owners}
  {V : Verts} {v j i : ℕ}

theorem inside_eq (h : Closed z.V z.J) (s : Owners) (i : ℕ) :
    ((Pricing.internal z.J s).filter fun e => s e.2.1=i) = induced z.J (z.partOf s i) := by
  ext e; simp only [Pricing.internal,induced,Route.Block.World.partOf,mem_fiber,mem_filter]
  by_cases he : e ∈ z.J
  · obtain ⟨hv,hw⟩ := h e he; grind
  · simp [he]

theorem inside_sum {M : Type} [AddCommMonoid M] (h : Closed z.V z.J)
    (s : Owners) (f : Route.Edge → M) :
    ∑ i ∈ names z.V s, ∑ e ∈ induced z.J (z.partOf s i), f e =
      ∑ e ∈ Pricing.internal z.J s, f e := by
  have hm : ∀ e ∈ Pricing.internal z.J s, s e.2.1 ∈ names z.V s :=
    fun _ he => name s (h _ (mem_filter.mp he).1).1
  rw [← sum_fiberwise_of_maps_to hm f]
  exact sum_congr rfl fun i _ => by rw [inside_eq h]

theorem external_eq (h : Closed z.V z.J) (s : Owners) (v : ℕ) :
    Route.Shard.external z.J (z.partOf s (s v)) v=Route.Cut.degree (Pricing.outside z.J s) v := by
  have he : Route.Cut.degree (induced z.J (z.partOf s (s v))) v =
      Route.Cut.degree (Pricing.internal z.J s) v := by
    rw [← inside_eq h,Route.Shard.degree_eq,sum_filter,Route.Shard.degree_eq]
    refine sum_congr rfl fun e he => ?_
    have := (mem_filter.mp he).2
    split
    · rfl
    · next hn =>
      have h₁ : e.2.1 ≠ v := by rintro he; rw [he] at hn; contradiction
      have h₂ : e.2.2 ≠ v := by rintro he; rw [this,he] at hn; contradiction
      simp [h₁,h₂]
  rw [Route.Shard.external,he,← Pricing.split_degree z.J s v,Nat.add_sub_cancel_left]

theorem loss_eq (h : Closed z.V z.J) (s : Owners) : z.loss s=(Pricing.outside z.J s).card := by
  have hs : z.kept s=(Pricing.internal z.J s).card := by
    simpa [Route.Block.World.kept] using inside_sum h s (fun _ => (1:ℕ))
  have := z.loss_add s; have := Pricing.split_count z.J s; omega

namespace Model
theorem loss (h : H ⊆ G.E) (r s : Owners) :
    (G.world r H).loss s=mass (active H (s ∘ r)) G.copies := by
  rw [loss_eq (world_closed h r),G.outside_eq,units_size ((active_sub _ _).trans h)]
theorem need (h : H ⊆ G.E) (r s : Owners) (v : ℕ) :
    Route.Patch.need G.a (G.world r H) ((G.world r H).partOf s (s v)) v =
      G.pad r v+(1+G.a.θ)*degree (active H (s ∘ r)) G.copies r v := by
  rw [Route.Patch.need,external_eq (world_closed h r),G.outside_eq,degree_units ((active_sub _ _).trans h)]
  rfl
end Model

theorem degree_mono (p : Arc → ℕ) (r : Owners) (hf : F ⊆ H) (v : ℕ) :
    degree F p r v ≤ degree H p r v := sum_le_sum_of_subset hf

theorem degree_sum {B : Base} (h : H ⊆ B.E) (r : Owners) (p : Arc → ℕ) :
    volume (degree H p r) (names B.X r) = 2*mass H p := by
  simp only [volume,degree,mass]; rw [sum_comm,mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [← mul_sum]
  obtain ⟨hu,hv⟩ := B.ends _ (h he)
  simp [hits,sum_add_distrib,name r hu,name r hv,mul_comm]

theorem hits_sum (H : SetE) (S : Verts) (p : Arc → ℕ) (r : Owners) :
    volume (degree H p r) S =
      ∑ e ∈ H, p e*(flag S (r (L e))+flag S (r (R e))) := by
  simp only [volume,degree]; rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_sum]; simp [hits,sum_add_distrib,flag]
theorem weigh (H : SetE) (S : Verts) (p : Arc → ℕ) :
    mass (touch H S) p ≤ volume (degree H p id) S := by
  rw [hits_sum,mass,touch,sum_filter]
  refine sum_le_sum fun e _ => ?_
  by_cases h1 : L e ∈ S <;> by_cases h2 : R e ∈ S <;> simp [h1,h2,flag]; omega

theorem Model.positive (G : Model) (v : ℕ) : 0 < G.weight v := by simp [weight]

theorem Model.weight_eq (G : Model) (S : Verts) : volume G.weight S=S.card+volume (degree G.E ones id) S := by
  simp [volume,Model.weight,sum_add_distrib]
theorem Model.total (G : Model) : volume G.weight G.X=G.X.card+2*G.E.card := by
  have he := degree_sum (B := G.toBase) (show G.E ⊆ G.E from Subset.rfl) id ones
  rw [G.weight_eq]
  congr 1; simpa [names,mass,ones] using he
end
end WM.Layer
