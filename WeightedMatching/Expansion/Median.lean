import WeightedMatching.Expansion.Intervals

/-! Weighted medians and their two small sides. The empty and zero-mass
cases do not require positive element weights. -/
namespace WM.Expansion
open Scale
noncomputable section

variable {V : Type}

def volume (X : Finset V) (μ : Vec V) := ∑ v ∈ X, μ v

def Small (X : Finset V) (μ : Vec V) (S : Finset V) :=
  2*volume S μ ≤ volume X μ

structure Median (X : Finset V) (μ z : Vec V) (m : ℝ) : Prop where
  lower : Small X μ (X.filter fun v => z v < m)
  upper : Small X μ (X.filter fun v => m < z v)

variable {X Y S : Finset V} {μ z : Vec V} {m : ℝ}

theorem vol_mono (hp : ∀ v ∈ X, 0 ≤ μ v) (hs : S ⊆ Y) (hy : Y ⊆ X) :
    volume S μ ≤ volume Y μ :=
  Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ hv _ => hp _ (hy hv))

theorem Small.sub (h : Small X μ Y) (hp : ∀ v ∈ X, 0 ≤ μ v) (hy : Y ⊆ X) (hs : S ⊆ Y) :
    Small X μ S := by
  unfold Small at *
  linarith only [h,vol_mono hp hs hy]

theorem vol_partition (X : Finset V) (μ : Vec V) (p : V → Prop) [DecidablePred p] :
    volume (X.filter p) μ + volume (X.filter fun v => ¬p v) μ = volume X μ :=
  Finset.sum_filter_add_sum_filter_not X p μ

theorem existence (hp : ∀ v ∈ X, 0 ≤ μ v) (z : Vec V) :
    ∃ m, Median X μ z m := by
  classical
  by_cases h : X.Nonempty
  · let T := X.filter fun v => volume X μ ≤ 2*volume (X.filter fun u => z u ≤ z v) μ
    have ht : T.Nonempty := by
      obtain ⟨v,hv,hm⟩ := X.exists_max_image z h
      have hs : X.filter (fun u => z u ≤ z v) = X := Finset.filter_true_of_mem hm
      have hz : 0 ≤ volume X μ := Finset.sum_nonneg hp
      exact ⟨v,Finset.mem_filter.mpr ⟨hv,by rw [hs]; linarith⟩⟩
    obtain ⟨v,hv,hm⟩ := T.exists_min_image z ht
    obtain ⟨hv',hh⟩ := Finset.mem_filter.mp hv
    refine ⟨z v,?_,?_⟩
    · let Y := X.filter fun u => z u < z v
      by_cases he : Y.Nonempty
      · obtain ⟨w,hw,hmax⟩ := Y.exists_max_image z he
        obtain ⟨hw',hlt⟩ := Finset.mem_filter.mp hw
        have hie : X.filter (fun u => z u ≤ z w) = Y := by
          ext u
          exact ⟨fun hu => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hu).1,lt_of_le_of_lt (Finset.mem_filter.mp hu).2 hlt⟩,
            fun hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,hmax u hu⟩⟩
        have hn : ¬ volume X μ ≤ 2 * volume Y μ := fun ha =>
          hlt.not_ge (hm _ (Finset.mem_filter.mpr ⟨hw',by rwa [hie]⟩))
        exact (lt_of_not_ge hn).le
      · change 2 * volume Y μ ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp he,volume,Finset.sum_empty,mul_zero]
        exact Finset.sum_nonneg hp
    · have he := vol_partition X μ (fun u => z u ≤ z v)
      simp only [not_le] at he
      unfold Small
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact ⟨0,by constructor <;> simp [Small,volume]⟩

end
end WM.Expansion
