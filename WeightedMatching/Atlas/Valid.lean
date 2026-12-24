import WeightedMatching.Atlas.Extension
namespace WM.Atlas.Chart
open Route.Refine Finset
open Layer (Base Arc SetE L R)
open Scale (Vec indicator)
open Lift (Net Diagram)
noncomputable section
variable {C : Chart} {i j v u χ : ℕ} {F : SetE} {b : Vec ℕ} {r A : ℝ}

structure Marked (C : Chart) (F : SetE) : Prop where
  fit : ∀ e ∈ F, L e<2^C.n ∧ R e<2^C.n
  marks : ∀ e ∈ F, (L e ∈ C.a.Z ∨ L e ∉ C.B.X) ∧ (R e ∈ C.a.Z ∨ R e ∉ C.B.X)
  disj : Disjoint C.a.H F
  pos : ∀ e ∈ F, 0<e.2
structure Priced (C : Chart) (F : SetE) (b : Vec ℕ) (r A : ℝ) : Prop where
  old : (net C.a.H).R b ≤ r
  robust : ∀ z, r ≤ A * (net (C.a.H ∪ F)).R z
  nonneg : 0 ≤ A

theorem Sound.valid (h : C.Sound) (hm : C.Marked F) (hp : C.Priced F b r A)
    (hex : Tower.Extends C.B C.a.H C.line χ) : (C.diagram F b r).Valid χ A := by
  refine ⟨?_,hm.disj,by ext; simp [diagram,net],h.path,?_,?_,?_,h.extend hex hm.fit b r,hp.old,hp.robust,
    Nat.cast_nonneg _,hp.nonneg⟩
  · intro e he
    exact (mem_union.mp he).elim (fun hh => C.B.pos e (h.sub hh)) (hm.pos e)
  · intro u hu v hv
    have hh : v ∈ C.a.Z ∨ v ∉ C.B.X := by
      obtain ⟨e,he,he'⟩ := hv
      rcases he' with rfl|rfl
      · exact (hm.marks e he).1
      · exact (hm.marks e he).2
    exact h.coincide (in_grid.mp hu) hh _
  · intro u hu; exact h.saved_cap (in_grid.mp hu) _
  · intro u hu; rw [h.a_eq]; exact h.t_le (in_grid.mp hu) _

theorem tree_iff : u ∈ (C.diagram F b r).tree ↔ u ∈ C.nodes ∧ 0<C.atNode C.t u :=
  mem_filter

theorem Sound.tree_card (h : C.Sound) (F : SetE) (b : Vec ℕ) (r : ℝ) :
    (C.diagram F b r).tree.card ≤ C.h*C.a.Z.card := by
  let f := fun p : ℕ × ℕ => C.key p.1 (C.here p.1 p.2)
  have hu : (C.diagram F b r).tree ⊆ ((range C.h) ×ˢ C.a.Z).image f := by
    intro u hu
    obtain ⟨hc,ht⟩ := tree_iff.mp hu
    have hi := in_grid.mp hc
    obtain ⟨v,hv,he⟩ := Save.lit_iff.mp (h.t_active hi ht)
    refine mem_image.mpr ⟨(high C.n u,v),mem_product.mpr ⟨mem_range.mpr hi,hv⟩,?_⟩
    simp only [f,he,key,addr_id]
  exact ((card_le_card hu).trans card_image_le).trans_eq (by rw [card_product,card_range])
end
end WM.Atlas.Chart
