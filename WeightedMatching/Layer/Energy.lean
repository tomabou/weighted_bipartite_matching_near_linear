import WeightedMatching.Layer.Step

/-! Each transferred real endpoint halves its block cardinality.
During a transfer the incidence cannot be charged to a copy which
is still hidden. New activations receive their entire budget here. -/
namespace WM.Layer
open Route.Refine Route.Cut Finset
noncomputable section

def level (G : Model) (r : Owners) (e : Arc) :=
  1+depth G.X r (L e)+depth G.X r (R e)
def energy (G : Model) (r : Owners) (F : SetE) := ∑ e ∈ F, G.copies e*level G r e
def limit (G : Model) := 2*(G.a.b+1)
def lock (G : Model) (H : SetE) (r u : Owners) :=
  8*G.a.θ*reserve G.X r G.weight + 6*energy G r (active H r) +
    8*G.a.θ*energy G r (active H u) + 2*H.card

variable {G : Model} {H F U : SetE} {r q s t : Owners} {b : Notice} {e : Arc}
  {c : ℕ}

theorem level_le (h : G.X.card ≤ 2^G.a.b) (r : Owners) (e : Arc) :
    level G r e+1 ≤ limit G := by
  have := depth_le h r (L e); have := depth_le h r (R e); unfold level limit; omega

theorem energy_bound (h : G.X.card ≤ 2^G.a.b) (q : Owners) (F : SetE) :
    energy G q F+mass F G.copies ≤ limit G*mass F G.copies := by
  rw [energy,mass,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← Nat.mul_succ,mul_comm (limit G)]; exact Nat.mul_le_mul_left _ (level_le h q e)
theorem energy_mono (G : Model) (r : Owners) (h : F ⊆ U) : energy G r F ≤ energy G r U :=
  sum_le_sum_of_subset h

theorem energy_spend (h : Change G.X G.a.n r b q) (hs : F ⊆ G.E) :
    energy G q F+mass (touch F (moved b)) G.copies ≤ energy G r F := by
  rw [energy,energy,mass,touch,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  obtain ⟨hu,hv⟩ := G.ends _ (hs he)
  have := h.finer.depth hu; have := h.finer.depth hv
  split
  · next hh =>
    rw [← Nat.mul_succ]; apply Nat.mul_le_mul_left
    unfold level
    rcases hh with hh|hh <;> have := h.half hh <;> omega
  · rw [add_zero]; apply Nat.mul_le_mul_left
    unfold level; omega

theorem energy_add (h : G.X.card ≤ 2^G.a.b) (hf : F ⊆ U)
    (hc : mass U G.copies=mass F G.copies+c) (q : Owners) :
    energy G q U+c ≤ energy G q F+limit G*c := by
  have hh : mass (U \ F) G.copies=c := by
    have := sum_sdiff (f := G.copies) hf
    unfold mass at *; omega
  have he := energy_bound h q (U \ F); rw [hh] at he
  have ht : energy G q (U \ F)+energy G q F=energy G q U := sum_sdiff hf
  omega

theorem touch_le (h : F ⊆ U) (p : Arc → ℕ) (S : Route.Verts) :
    mass (touch U S) p ≤ mass (touch F S) p+mass (U \ F) p := by
  have hh : mass (touch U S) p=mass (touch (U \ F) S) p+mass (touch F S) p := by
    have h' := mass_union p (show Disjoint (touch (U \ F) S) (touch F S) from
      sdiff_disjoint.mono (touch_sub ..) (touch_sub ..))
    rw [touch,touch,← filter_union,sdiff_union_of_subset h] at h'
    exact h'
  have := mass_mono p (touch_sub (U \ F) S); omega

theorem activation (h : G.X.card ≤ 2^G.a.b) (he : Change G.X G.a.n r b q)
    (hs : H ⊆ G.E) (hc : mass (active H q) G.copies=mass (active H r) G.copies+c) :
    energy G q (active H q)+mass (touch (active H q) (moved b)) G.copies ≤
      energy G r (active H r)+limit G*c := by
  have hu := active_next he hs
  have := energy_spend he ((active_sub H r).trans hs)
  have := energy_add h hu hc q
  have := touch_le hu G.copies (moved b)
  have hm : mass (active H q \ active H r) G.copies+mass (active H r) G.copies =
      mass (active H q) G.copies := sum_sdiff hu
  omega

theorem active_finer (h : refines G.X s t) (hs : H ⊆ G.E) :
    active H s ⊆ active H t := by
  intro e he
  obtain ⟨he,hx⟩ := mem_active.mp he
  obtain ⟨hu,hv⟩ := G.ends _ (hs he)
  exact mem_active.mpr ⟨he,fun hy => hx (h _ hu _ hv hy)⟩
theorem cross_gain (h : G.X.card ≤ 2^G.a.b) (hs : H ⊆ G.E) (r : Owners)
    (he : refines G.X s t) (hc : mass (active H t) G.copies=mass (active H s) G.copies+c) :
    lock G H r t ≤ lock G H r s+8*G.a.θ*(limit G*c) := by
  have hh := energy_add h (active_finer he hs) hc r
  have := Nat.mul_le_mul_left (8*G.a.θ) (le_trans (Nat.le_add_right _ _) hh)
  unfold lock; rw [mul_add] at this; omega

end
end WM.Layer
