import WeightedMatching.Layer.Plan
namespace WM.Layer
open Finset Route.Refine Route.Cut
open Route.Patch (need Transition)
noncomputable section
variable {G : Model} {H : SetE} {r s : Owners} {e : Arc} {l : List Route.Edge}

theorem active_erase (H : SetE) (r : Owners) (e : Arc) :
    active (H.erase e) r=(active H r).erase e := by ext; simp; tauto
theorem delete_smaller (h : H ⊆ G.E) (r s : Owners) (e : Arc) :
    Smaller G H r s (H.erase e) r s := by
  intro v _
  change need _ _ ((G.world r (H.erase e)).partOf s (s v)) _ ≤
    need _ _ ((G.world r H).partOf s (s v)) _
  rw [Model.need h,Model.need ((erase_subset e H).trans h),active_erase]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (degree_mono _ _ (erase_subset ..) _)) _

theorem remove (h : H ⊆ G.E) (he : e ∈ H) (hl : ListOf G r s (s (r (L e))) {e} l) :
    Transition G.a (G.world r H) s (G.world r (H.erase e)) s (s (r (L e))) (none,l,[]) := by
  have hd : Delta G H r s (H.erase e) r s (s (r (L e))) {e} ∅ := by
    refine ⟨h,(erase_subset e H).trans h,singleton_subset_iff.mpr he,empty_subset _,?_,
      fun _ _ => rfl,fun _ _ => ⟨rfl,rfl⟩,?_,by simp⟩
    · ext f; simp; tauto
    · intro f hf; rw [mem_singleton.mp hf]; exact .inl rfl
  exact hd.transfer hl (list_empty ..) (.same rfl (fun _ _ => rfl)) (delete_smaller h r s e)
    (name s (name r (G.ends _ (h he)).1)) (fun _ ht => ht)
    (fun _ _ => ⟨rfl,fun _ _ => rfl⟩)

def lost (p : Arc → ℕ) (r : Owners) (e : Arc) := if r (L e)=r (R e) then 0 else p e
theorem delete_mass (r : Owners) (he : e ∈ H) (p : Arc → ℕ) :
    mass (active (H.erase e) r) p+lost p r e=mass (active H r) p := by
  rw [active_erase,lost]; split
  · next hh =>
    rw [erase_eq_of_notMem (by simp [hh]),add_zero]
  · next hh => exact sum_erase_add _ _ (mem_active.mpr ⟨he,hh⟩)
theorem delete_work (h : H ⊆ G.E) (he : e ∈ H) (hl : ListOf G r s (s (r (L e))) {e} l) :
    Route.Patch.work (none,l,[]) ≤ lost G.copies r e+1 := by
  have hh := hl.le ((singleton_subset_iff.mpr he).trans h)
  have he' : mass (active {e} r) G.copies=lost G.copies r e := by
    by_cases he : r (L e)=r (R e) <;> simp [active,mass,sum_filter,he,lost]
  simpa [Route.Patch.work,Route.Patch.increase,Route.Patch.credit,← he'] using hh

end
end WM.Layer
