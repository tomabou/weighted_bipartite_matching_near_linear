import WeightedMatching.Expansion.Median

/-!
# Coarea and the extension inequality (18)

No integration theory is needed. We sum the cut inequalities against
the lengths of adjacent intervals between vertex prices. -/
namespace WM.Expansion
open Scale Lift Intervals
noncomputable section
variable {ι V : Type} [DecidableEq V]

def Closed (G : Net ι V) (X : Finset V) :=
  ∀ e ∈ G.E, G.D.tail e ∈ X ∧ G.D.head e ∈ X

def Expands (G : Net ι V) (X : Finset V) (μ : Vec V) (σ : ℝ) :=
  ∀ S ⊆ X, Small X μ S → σ * volume S μ ≤ G.tv (indicator S)

variable {G : Net ι V} {X : Finset V} {μ z : Vec V} {σ m : ℝ}

def slice (X : Finset V) (z : Vec V) (t : ℝ) := X.filter (fun v => t < z v)

omit [DecidableEq V] in
theorem slice_area {S : Finset ℝ} {L : ℝ} {w : Vec ℝ} (hw : Exact S L w)
    (hz : ∀ v ∈ X, z v ∈ S) (μ : Vec V) :
    area S w (fun t => volume (slice X z t) μ) = dot X μ z := by
  simp only [volume,slice,Finset.sum_filter]
  rw [area_sum S w X (fun v t => if t < z v then μ v else 0)]
  apply Finset.sum_congr rfl
  intro v hv
  have ht : (fun t => if t < z v then μ v else 0) = fun t => μ v * before (z v) t := by
    funext t; simp only [before,mul_ite,mul_one,mul_zero]
  rw [ht,area_mul,hw.exact _ (hz _ hv)]

theorem boundary_area {S : Finset ℝ} {L : ℝ} {w : Vec ℝ} (hw : Exact S L w)
    (hz : ∀ v ∈ X, z v ∈ S) (hc : Closed G X) :
    area S w (fun t => G.tv (indicator (slice X z t))) = G.tv z := by
  unfold Net.tv norm
  rw [area_sum S w G.E (fun e t => G.w e * |G.D.B (indicator (slice X z t)) e|)]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨ha,hb⟩ := hc _ he
  have hv {v} (hv : v ∈ X) (t) : indicator (slice X z t) v = before (z v) t := by
    simp only [indicator,slice,Finset.mem_filter,hv,true_and,before]
  simp only [Tree.Ends.B,hv ha,hv hb]
  rw [area_mul S w (fun t => |before (z (G.D.tail e)) t - before (z (G.D.head e)) t|),
    hw.segment (hz _ ha) (hz _ hb)]

theorem coarea (hc : Closed G X) (he : Expands G X μ σ)
    (hz : ∀ v ∈ X, 0 ≤ z v) (hs : ∀ t, 0 ≤ t → Small X μ (slice X z t)) :
    σ * dot X μ z ≤ G.tv z := by
  let S := insert 0 (X.image z)
  let L := S.max' ⟨0,Finset.mem_insert_self _ _⟩
  have hz' : ∀ v ∈ X, z v ∈ S := fun v hv => Finset.mem_insert_of_mem (Finset.mem_image_of_mem z hv)
  have hp : ∀ t ∈ S, 0 ≤ t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact le_rfl
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
      exact hz _ hv
  obtain ⟨w,hw⟩ := intervals (S := S) (L := L) (Finset.mem_insert_self _ _)
    (fun t ht => ⟨hp _ ht,S.le_max' _ ht⟩)
  rw [← slice_area hw hz',← area_mul,← boundary_area hw hz' hc]
  exact area_mono hw (fun t ht => he _ (Finset.filter_subset _ _) (hs _ (hp _ ht)))

omit [DecidableEq V] in
theorem split_abs (a b m : ℝ) :
    |a-b| = |max (a-m) 0 - max (b-m) 0| + |max (m-a) 0 - max (m-b) 0| := by
  rcases le_total a b with hab | hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr (max_le_max (sub_le_sub hab le_rfl) le_rfl)),
      abs_of_nonneg (sub_nonneg.mpr (max_le_max (sub_le_sub_left hab m) le_rfl))]
    simp only [max_def]
    split_ifs <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hab),
      abs_of_nonneg (sub_nonneg.mpr (max_le_max (sub_le_sub hab le_rfl) le_rfl)),
      abs_of_nonpos (sub_nonpos.mpr (max_le_max (sub_le_sub_left hab m) le_rfl))]
    simp only [max_def]
    split_ifs <;> linarith

theorem deviation (hc : Closed G X) (he : Expands G X μ σ)
    (hp : ∀ v ∈ X, 0 ≤ μ v) (hm : Median X μ z m) :
    σ * norm X μ (fun v => z v - m) ≤ G.tv z := by
  let f := fun v => max (z v - m) 0
  let g := fun v => max (m - z v) 0
  have hf : σ * dot X μ f ≤ G.tv f := by
    apply coarea hc he (fun _ _ => le_max_right _ _)
    intro t ht
    apply hm.upper.sub hp (Finset.filter_subset _ _)
    intro v hv
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hv
    dsimp [f] at h'
    exact Finset.mem_filter.mpr ⟨h,by rcases lt_max_iff.mp h' with hh|hh <;> linarith⟩
  have hg : σ * dot X μ g ≤ G.tv g := by
    apply coarea hc he (fun _ _ => le_max_right _ _)
    intro t ht
    apply hm.lower.sub hp (Finset.filter_subset _ _)
    intro v hv
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hv
    dsimp [g] at h'
    exact Finset.mem_filter.mpr ⟨h,by rcases lt_max_iff.mp h' with hh|hh <;> linarith⟩
  have ht : G.tv z = G.tv f + G.tv g := by
    unfold Net.tv norm
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by
      rw [← mul_add,Tree.Ends.B,split_abs _ _ m]; rfl
  have hh : norm X μ (fun v => z v - m) = dot X μ f + dot X μ g := by
    unfold dot
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by
      rw [← mul_add]
      congr 1
      simp only [f,g,max_def,abs_eq_max_neg]
      split_ifs <;> linarith
  rw [ht,hh,mul_add]
  exact add_le_add hf hg

end
end WM.Expansion
