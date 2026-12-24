import WeightedMatching.Expansion.Pricing
import WeightedMatching.Round.Grid

/-! The common shift of (33). Multiples of the grid width are found by
a fixed number of comparisons once the range is bounded. -/
namespace WM.Robust
open Scale Intervals
noncomputable section

structure Aligned (L x y : ℝ) : Prop where
  lower : y ≤ x
  upper : x < y + L
  multiple : ∃ i : ℤ, y = i*L

def mark (L x y : ℝ) := y + L - x
def snap (L x y t : ℝ) := if t < mark L x y then y else y+L

def origin (b : ℕ) (L x : ℝ) :=
  let B := 2^b * L
  Round.floorGrid (x+B) (2*B) (b+1) - B

variable {L x y a b ξ : ℝ} {S : Finset ℝ} {w : Vec ℝ}

theorem origin_aligned (k : ℕ) (h : |x| < 2^k * L) : Aligned L x (origin k L x) := by
  have h₁ := abs_lt.mp h
  obtain ⟨hl,hu,i,hi⟩ := Round.grid_spec
    (show 0 ≤ x+2^k*L by linarith only [h₁.1])
    (show x+2^k*L < 2*(2^k*L) by linarith only [h₁.2]) (k+1)
  have he : 2*(2^k*L)/2^(k+1) = L := by rw [pow_succ']; field_simp
  rw [he] at hu hi
  unfold origin
  simp only
  refine ⟨by linarith,by linarith,(i:ℤ)-2^k,?_⟩
  rw [hi]; push_cast; ring

theorem Aligned.pos (h : Aligned L x y) : 0 < mark L x y := sub_pos.mpr h.upper
theorem Aligned.le (h : Aligned L x y) : mark L x y ≤ L := by
  unfold mark; linarith only [h.lower]

theorem snap_integral (hw : Exact S L w) (h : mark L x y ∈ S) :
    area S w (snap L x y) = L*x := by
  have he : snap L x y = fun t => y+L - L*before (mark L x y) t := by
    funext t
    simp only [snap,before]; split <;> ring
  rw [he,area_sub,area_const hw,area_mul,hw.exact _ h]
  unfold mark; ring

theorem Aligned.remainder (h : Aligned L x y) (hξ : 0 ≤ ξ ∧ ξ < L) :
    0 ≤ x + ξ - snap L x y ξ ∧ x + ξ - snap L x y ξ < L := by
  unfold snap mark
  split <;> constructor <;> linarith [h.lower,h.upper]

theorem Aligned.integral (h : Aligned L x y) (ξ : ℝ) : ∃ i : ℤ, snap L x y ξ = i * L := by
  obtain ⟨i,hi⟩ := h.multiple
  unfold snap
  split
  · exact ⟨i,hi⟩
  · exact ⟨i+1,by rw [hi]; push_cast; ring⟩

def gap (L x y a b ξ : ℝ) := snap L x y ξ - snap L a b ξ

theorem gap_close (hx : Aligned L x y) (ha : Aligned L a b) (hξ : 0 ≤ ξ ∧ ξ < L) :
    |gap L x y a b ξ - (x-a)| < L := by
  rw [gap,abs_lt]
  constructor <;> linarith only [hx.remainder hξ,ha.remainder hξ]

theorem gap_large (hx : Aligned L x y) (ha : Aligned L a b) (ξ : ℝ) :
    gap L x y a b ξ = 0 ∨ L ≤ |gap L x y a b ξ| := by
  obtain ⟨i,hi⟩ := hx.integral ξ
  obtain ⟨j,hj⟩ := ha.integral ξ
  have hL : 0 ≤ L := by linarith only [hx.lower,hx.upper]
  rw [gap,hi,hj,← sub_mul,abs_mul,abs_of_nonneg hL]
  by_cases h : i = j
  · exact .inl (by rw [h,sub_self,zero_mul])
  have hu : (1:ℝ) ≤ |(i:ℝ)-j| := by
    rcases lt_or_gt_of_ne h with h|h
    · have ht : (1:ℝ) ≤ (j:ℝ)-i := by exact_mod_cast (show (1:ℤ) ≤ j-i by omega)
      exact ht.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · exact (show (1:ℝ) ≤ (i:ℝ)-j by exact_mod_cast (show (1:ℤ) ≤ i-j by omega)).trans (le_abs_self _)
  exact .inr (le_mul_of_one_le_left hL hu)

theorem gap_mono (hx : Aligned L x y) (ha : Aligned L a b) (hξ : 0 ≤ ξ ∧ ξ < L)
    (h : a ≤ x) : 0 ≤ gap L x y a b ξ := by
  by_contra! hn
  have hh := (gap_large hx ha ξ).resolve_left hn.ne
  rw [abs_of_neg hn] at hh
  linarith only [h,hh,(abs_lt.mp (gap_close hx ha hξ)).1]

theorem gap_integral (hw : Exact S L w) (hs : ∀ ξ ∈ S, 0 ≤ ξ ∧ ξ < L)
    (hx : Aligned L x y) (ha : Aligned L a b)
    (hm : mark L x y ∈ S ∨ mark L x y = L)
    (hn : mark L a b ∈ S ∨ mark L a b = L) :
    area S w (fun ξ => |gap L x y a b ξ|) = L*|x-a| := by
  have hu {c d : ℝ} (h : mark L c d ∈ S ∨ mark L c d = L) : area S w (snap L c d) = L*c := by
    rcases h with h|h
    · exact snap_integral hw h
    · have hd : d = c := by unfold mark at h; linarith
      rw [area_eq (g := fun _ => c) (fun t ht => by
        rw [snap,if_pos (show t < mark L c d by rw [h]; exact (hs _ ht).2),hd]),area_const hw]
  rcases le_total a x with h|h
  · rw [area_eq (g := gap L x y a b) (fun _ hh => abs_of_nonneg (gap_mono hx ha (hs _ hh) h))]
    unfold gap
    rw [area_sub,hu hm,hu hn,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [area_eq (g := gap L a b x y) (fun ξ hh => by
      rw [gap,gap,abs_sub_comm]; exact abs_of_nonneg (gap_mono ha hx (hs _ hh) h))]
    unfold gap
    rw [area_sub,hu hn,hu hm,abs_of_nonpos (sub_nonpos.mpr h)]
    ring

end
end WM.Robust
