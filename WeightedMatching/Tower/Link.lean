import WeightedMatching.Layer.Launch

/-! Coupling the budgets at consecutive resolutions. The cumulative loss
at the next layer includes one rounding unit for each erased original. -/
namespace WM.Tower
open Layer Route.Refine Finset
noncomputable section

structure Next (G J : Model) : Prop where
  base : J.toBase=G.toBase
  setup : J.a=G.a
  bits : J.k=G.k
  ratio : J.τ=G.τ/G.a.θ

def Link (G : Model) (H : SetE) (f d : ℕ) := d ≤ G.a.θ*(f+(G.E.card-H.card))
variable {G J : Model} {H : SetE} {N f d i : ℕ} {e : Arc} {r : Owners}
  {I : Layer.Index} {vs : List ℕ}

namespace Next
variable (h : Next G J)
include h

theorem copies (he : e ∈ G.E) : J.copies e ≤ G.a.θ*(G.copies e+1) := by
  have hv := J.copies_le (e:=e) (by rw [h.base]; exact he)
  rw [h.ratio,← mul_div_assoc] at hv
  have ht := (div_le_iff₀ (by exact_mod_cast G.a.ok.factor : (0:ℝ) < G.a.θ)).mp hv
  have hu := (mul_le_mul_of_nonneg_right (G.enough_copies he).le (Nat.cast_nonneg G.a.θ))
  have hl := (mul_le_mul_iff_left₀ G.scale).mp
    (ht.trans (hu.trans_eq (show _=((G.a.θ:ℝ)*(G.copies e+1))*G.τ by ring)))
  exact_mod_cast hl

theorem mass_le (hs : H ⊆ G.E) :
    mass H J.copies ≤ G.a.θ*(mass H G.copies + H.card) := by
  have hx : mass H J.copies ≤ ∑ e ∈ H, G.a.θ*(G.copies e+1) :=
    sum_le_sum fun e he => h.copies (hs he)
  simpa [← mul_sum,sum_add_distrib,mass] using hx

theorem input (hs : H ⊆ G.E) (hn : G.X.card+G.E.card ≤ N)
    (ht : used G H r f ≤ N) (hl : Link G H f d) : small J N H r d := by
  have hm := h.mass_le ((active_sub H r).trans hs)
  have hc := card_le_card (active_sub H r)
  have he := card_le_card hs
  rw [small,used,h.setup]
  apply le_trans (Nat.add_le_add hm hl)
  rw [← mul_add]
  unfold used at ht
  calc
    _ ≤ G.a.θ*(2*N) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem erase (hs : H ⊆ G.E) (he : e ∈ H) (hl : Link G H f d) (r : Owners) :
    Link G (H.erase e) (f+lost G.copies r e) (d+lost J.copies r e) := by
  have ht : lost J.copies r e ≤ G.a.θ*(lost G.copies r e+1) := by
    unfold lost; split
    · exact Nat.zero_le _
    · exact h.copies (hs he)
  refine (Nat.add_le_add hl ht).trans ?_
  rw [← mul_add,card_erase_of_mem he]
  have := card_le_card hs; have := card_pos.mpr (show H.Nonempty from ⟨e,he⟩)
  exact Nat.mul_le_mul_left _ (by omega)

theorem current (ht : Current G.toBase G.a.n H I) : Current J.toBase J.a.n H I := by
  rw [h.base,h.setup]; exact ht

theorem listing (hv : Listing G vs i) : Listing J vs 0 :=
  ⟨by rw [h.base]; exact hv.nonempty,Route.Patch.zero_fit _,hv.unique,
    by rw [h.base]; exact hv.eq,by rw [h.setup]; exact hv.fits⟩
theorem fee : J.unitCost=G.unitCost := by
  simp only [Model.unitCost,Model.cost,Model.firstCost,rate,h.setup,h.bits]

end Next
end
end WM.Tower
