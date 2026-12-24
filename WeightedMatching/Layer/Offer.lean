import WeightedMatching.Layer.Account
namespace WM.Layer
open Route.Refine Route.Cut Finset
open Route.Repair (ratio)
noncomputable section

/-- Budget available before a repair is invoked. -/
structure Offer (G : Model) (N : ℕ) (U : SetE) (q u : Owners) (d f C w k : ℕ) : Prop where
  sub : U ⊆ G.E
  input : small G N U q d
  current : used G U u f=C
  saved : w+(k+1)+lock G U q u ≤ allot G N (used G U q d) C

variable {G : Model} {H U : SetE} {r q s t : Owners} {b : Notice} {e : Arc}
  {N P C c k d f d' f' w : ℕ} {x : State} {y : Step}

theorem Account.offer_space (a : Account G N H r s d f w x) (h : Budget G N)
    (o : Offer G N U q (s ∘ r) d' f' (used G H (s ∘ r) f) w k) : Space G x k :=
  a.room h (by have := o.saved; omega) o.input

theorem finish (a : Account G N H r s d f w x) (h : Budget G N)
    (o : Offer G N U q (s ∘ r) d' f' (used G H (s ∘ r) f) w k)
    (hr : Result G r s x U q k y) :
    ∃ t, Account G N U q t d' f' (w+(k+1)) y.1 ∧ Trace G.X G.a.n (s ∘ r) y.2 (t ∘ q) := by
  obtain ⟨t,ht,hl,c,i,he,hv,hi,hp⟩ := hr
  have hc := cross_gain h.space o.sub q hl.finer he
  have hu : used G U (t ∘ q) f'=used G H (s ∘ r) f+c := by
    rw [← o.current,used,used,he,add_right_comm]
  refine ⟨t,⟨ht,o.sub,o.input,?_,?_,?_⟩,hl⟩
  · have hs := o.saved
    rw [hu]
    unfold allot at hs ⊢; unfold limit at hc
    ring_nf at hc hs ⊢; omega
  · rw [hu,mul_add,hv]
    have := a.volume; omega
  · rw [hu,mul_add,mul_add]
    have := a.splits; have := Nat.mul_le_mul_left (2*G.a.b) (show i ≤ k+1 by omega)
    omega

theorem shrink (r : Owners) (he : e ∈ H) (G : Model)
    :
    energy G r (H.erase e)+G.copies e ≤ energy G r H := by
  conv_rhs => rw [energy,← sum_erase_add _ _ he]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by unfold level; omega)) _

theorem remove_lock (G : Model) (he : e ∈ H) (r s : Owners) :
    lock G (H.erase e) r s + (lost G.copies r e + 2) ≤ lock G H r s := by
  have hx : energy G r (active (H.erase e) r)+lost G.copies r e ≤ energy G r (active H r) := by
    rw [active_erase,lost]
    split
    · rw [add_zero]; exact energy_mono _ _ (erase_subset ..)
    · next hn => exact shrink r (mem_active.mpr ⟨he,hn⟩) G
  have hy := energy_mono G r (filter_subset_filter (fun e => s (L e) ≠ s (R e)) (erase_subset e H))
  change energy G r (active (H.erase e) s) ≤ energy G r (active H s) at hy
  have := Nat.mul_le_mul_left (8*G.a.θ) hy
  have := card_erase_add_one he
  unfold lock; omega
theorem used_delete (G : Model) (r : Owners) (he : e ∈ H) (d : ℕ) :
    used G (H.erase e) r (d+lost G.copies r e)=used G H r d := by
  have := delete_mass r he G.copies
  unfold used; omega
theorem deletion (a : Account G N H r s d f w x) (he : e ∈ H) :
    Offer G N (H.erase e) r (s ∘ r) (d+lost G.copies r e)
      (f+lost G.copies (s ∘ r) e) (used G H (s ∘ r) f) w (lost G.copies r e+1) := by
  refine ⟨(erase_subset ..).trans a.sub,?_,used_delete G _ he _,?_⟩
  · rw [small,used_delete G _ he]; exact a.input
  rw [used_delete G _ he]
  have := remove_lock G he r (s ∘ r); have := a.saved; omega
end
end WM.Layer
