import WeightedMatching.Save.Marks
namespace WM.Save
open Route.Refine Route.Cut Finset
open Route (Verts)
open Tower (boundary)
open Layer (Base SetE Arc L R)
noncomputable section

def total (H : SetE) := ∑ e ∈ H, e.2
def Bounded (k : ℕ) (x : ℝ) :=
  0 ≤ x ∧ (0<x → 1/(Ruler.size k:ℝ)^5 ≤ x) ∧ x ≤ (Ruler.size k:ℝ)^5
def levels (k : ℕ) (x : ℝ) :=
  (range (10*k+1)).filter fun i => (2:ℝ)^i ≤ x*(Ruler.size k:ℝ)^5
def rank (k : ℕ) (x : ℝ) := (levels k x).card
def cut (B : Base) (H : SetE) (r : Owners) (i : ℕ) := boundary H (fiber B.X r i)
def crossing (S : Verts) (e : Arc) := (L e ∈ S ∧ R e ∉ S) ∨ (R e ∈ S ∧ L e ∉ S)
instance (S : Verts) (e : Arc) : Decidable (crossing S e) := by unfold crossing; infer_instance

variable {B : Base} {H F : SetE} {k n N i : ℕ} {x y : ℝ} {S : Verts}
@[simp] theorem mem_levels : i ∈ levels k x ↔ i ≤ 10*k ∧ (2:ℝ)^i ≤ x*(Ruler.size k:ℝ)^5 := by
  simp [levels,Nat.lt_succ_iff]
theorem rank_le (k : ℕ) (x : ℝ) : rank k x ≤ 10*k+1 :=
  (card_le_card (filter_subset ..)).trans_eq (card_range _)
@[simp] theorem rank_zero (k : ℕ) : rank k 0=0 := by
  have hz : levels k 0=∅ :=
    eq_empty_of_forall_notMem fun i hi => by
      have := (mem_levels.mp hi).2; rw [zero_mul] at this
      exact (by positivity : (0:ℝ)<2^i).not_ge this
  simp [rank,hz]
theorem bounded_zero (k : ℕ) : Bounded k 0 := ⟨le_rfl,by simp,by positivity⟩

theorem drop (hx : Bounded k x) (hy : 0 ≤ y) (hd : 2*y < x) : rank k y+1 ≤ rank k x := by
  have hm : 0 < (Ruler.size k:ℝ)^5 := by have := Ruler.size_pos k; positivity
  have hp : (levels k x).Nonempty := ⟨0,mem_levels.mpr ⟨Nat.zero_le _,by
    rw [pow_zero]; exact (div_le_iff₀ hm).mp (hx.2.1 (by linarith))⟩⟩
  let i := (levels k x).max' hp
  have hi : i ∈ levels k x := max'_mem _ hp
  have hu : x*(Ruler.size k:ℝ)^5 ≤ (2:ℝ)^(10*k) := by
    apply le_trans (mul_le_mul_of_nonneg_right hx.2.2 hm.le)
    rw [← pow_add]; exact_mod_cast (Ruler.size_pow k 10).le
  have hl : levels k y ⊂ levels k x := by
    refine ⟨fun j hj => mem_levels.mpr ⟨(mem_levels.mp hj).1,(mem_levels.mp hj).2.trans
      (mul_le_mul_of_nonneg_right (by linarith) hm.le)⟩,?_⟩
    intro h
    have hj := (mem_levels.mp (h hi)).2
    have ha : (2:ℝ)^(i+1) < x*(Ruler.size k:ℝ)^5 := by
      rw [pow_succ]; linarith [mul_lt_mul_of_pos_right hd hm]
    have hb := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (ha.trans_le hu)
    have hc : i+1 ≤ i := le_max' _ _ (mem_levels.mpr ⟨hb.le,ha.le⟩)
    omega
  exact card_lt_card hl

theorem boundary_eq (H : SetE) (S : Verts) :
    boundary H S=total (H.filter (crossing S)) := by
  rw [boundary,total,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases hl : L e ∈ S <;> by_cases hr : R e ∈ S <;> simp [Scale.indicator,crossing,hl,hr]
theorem total_nonneg (hs : H ⊆ B.E) : 0 ≤ total H :=
  sum_nonneg fun _ he => (B.pos _ (hs he)).le
theorem total_mono (hs : H ⊆ B.E) (hf : F ⊆ H) : total F ≤ total H :=
  sum_le_sum_of_subset_of_nonneg hf fun _ he _ => (B.pos _ (hs he)).le
theorem boundary_mono (hs : H ⊆ B.E) (hf : F ⊆ H) (S : Verts) : boundary F S ≤ boundary H S := by
  rw [boundary_eq,boundary_eq]
  exact total_mono ((filter_subset _ _).trans hs) (filter_subset_filter _ hf)
theorem bounded (b : Ruler.Limits B n k N) (hs : H ⊆ B.E) (S : Verts) :
    Bounded k (boundary H S) := by
  rw [boundary_eq]
  have hh := (filter_subset (crossing S) H).trans hs
  refine ⟨total_nonneg hh,?_,(total_mono Subset.rfl hh).trans b.total⟩
  intro hu
  have he : (H.filter (crossing S)).Nonempty := by
    by_contra ha; rw [not_nonempty_iff_eq_empty.mp ha] at hu; simp [total] at hu
  obtain ⟨e,he⟩ := he
  apply le_trans (b.lower _ (hh he))
  exact single_le_sum (f:=Prod.snd) (fun e he => (B.pos _ (hh he)).le) he
end
end WM.Save
