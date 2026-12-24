import WeightedMatching.Lift.Net
import Mathlib.Data.Finset.Max

/-! Finite interval sums for the coarea estimate and the common-shift
argument. All cuts are evaluated at left endpoints. A right endpoint
equal to the total length may be included with weight zero. -/
namespace WM.Intervals
open Scale
noncomputable section

def before (x t : ℝ) := if t < x then (1:ℝ) else 0

def area (S : Finset ℝ) (w f : Vec ℝ) := dot S w f

structure Exact (S : Finset ℝ) (L : ℝ) (w : Vec ℝ) : Prop where
  nn : ∀ t ∈ S, 0 ≤ w t
  total : ∑ t ∈ S, w t = L
  exact : ∀ x ∈ S, area S w (before x) = x

variable {S : Finset ℝ} {w f g : Vec ℝ} {L x y : ℝ}

theorem intervals (h0 : 0 ∈ S) (h : ∀ x ∈ S, 0 ≤ x ∧ x ≤ L) : ∃ w, Exact S L w := by
  induction S using Finset.induction_on_max generalizing L with
  | h0 => simp at h0
  | step a s ha ih =>
    have hab := h a (Finset.mem_insert_self _ _)
    have hn : a ∉ s := fun he => (ha _ he).false
    by_cases h' : 0 ∈ s
    · obtain ⟨v,hv⟩ := ih h' (L := a) (fun t ht =>
        ⟨(h t (Finset.mem_insert_of_mem ht)).1,(ha _ ht).le⟩)
      let u := fun t => if t = a then L-a else v t
      have hu (t : ℝ) (ht : t ∈ s) : u t = v t := if_neg (ha t ht).ne
      refine ⟨u,?_,?_,?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · simp only [u,if_pos rfl]
          exact sub_nonneg.mpr hab.2
        · rw [hu _ ht]
          exact hv.nn _ ht
      · rw [Finset.sum_insert hn,Finset.sum_congr rfl hu,hv.total]
        simp [u]
      · intro x hx
        rw [area,dot,Finset.sum_insert hn,Finset.sum_congr (s₂ := s) rfl
          (g := fun t => v t * before x t) (fun t ht => by rw [hu _ ht])]
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [Finset.sum_congr (s₂ := s) rfl (g := v)
            (fun t ht => by simp only [before,if_pos (ha t ht),mul_one]),hv.total]
          simp [before]
        · have hlt := ha _ hx
          rw [show before x a = 0 from if_neg hlt.not_gt,mul_zero,zero_add]
          exact hv.exact _ hx
    · have ha0 := (Finset.mem_insert.mp h0).resolve_right h'
      subst a
      have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht =>
        (ha _ ht).not_ge (h _ (Finset.mem_insert_of_mem ht)).1
      subst s
      refine ⟨fun _ => L,?_,?_,?_⟩
      · exact fun _ _ => hab.2
      · simp
      · simp [area,dot,before]

theorem area_const (hw : Exact S L w) (x : ℝ) : area S w (fun _ => x) = L*x := by
  rw [area,dot,← Finset.sum_mul,hw.total]

theorem area_sub (S : Finset ℝ) (w f g : Vec ℝ) :
    area S w (fun t => f t - g t) = area S w f - area S w g := dot_sub_right _ _ _ _

theorem area_add (S : Finset ℝ) (w f g : Vec ℝ) :
    area S w (fun t => f t + g t) = area S w f + area S w g := by
  simp only [area,dot,mul_add,Finset.sum_add_distrib]

theorem area_mul (S : Finset ℝ) (w f : Vec ℝ) (a : ℝ) :
    area S w (fun t => a * f t) = a * area S w f := dot_scale _ _ _ _

theorem area_mono (hw : Exact S L w) (h : ∀ t ∈ S, f t ≤ g t) :
    area S w f ≤ area S w g :=
  Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h _ ht) (hw.nn t ht)

theorem area_eq (h : ∀ t ∈ S, f t = g t) :
    area S w f = area S w g := Finset.sum_congr rfl fun t ht => by rw [h _ ht]

theorem area_sum {ι : Type} (S : Finset ℝ) (w : Vec ℝ) (E : Finset ι) (f : ι → Vec ℝ) :
    area S w (fun t => ∑ i ∈ E, f i t) = ∑ i ∈ E, area S w (f i) := by
  simp only [area,dot,Finset.mul_sum]
  exact Finset.sum_comm

theorem Exact.segment (hw : Exact S L w) (hx : x ∈ S) (hy : y ∈ S) :
    area S w (fun t => |before x t - before y t|) = |x-y| := by
  rcases le_total x y with h | h
  · have hp (t) : before x t ≤ before y t := by
      unfold before; split_ifs <;> linarith
    simp only [abs_of_nonpos (sub_nonpos.mpr (hp _)),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    rw [area_sub,hw.exact _ hx,hw.exact _ hy]
  · have hp (t) : before y t ≤ before x t := by
      unfold before; split_ifs <;> linarith
    simp only [abs_of_nonneg (sub_nonneg.mpr (hp _)),abs_of_nonneg (sub_nonneg.mpr h)]
    rw [area_sub,hw.exact _ hx,hw.exact _ hy]

theorem Exact.best (hw : Exact S L w) (hl : 0 < L) (hS : S.Nonempty) (f : Vec ℝ)
    (ha : area S w f ≤ L * x) : ∃ t ∈ S, f t ≤ x := by
  obtain ⟨t,ht,hm⟩ := S.exists_min_image f hS
  refine ⟨t,ht,le_of_mul_le_mul_left ?_ hl⟩
  rw [← area_const hw]
  exact (area_mono hw (fun _ hu => hm _ hu)).trans ha

end
end WM.Intervals
