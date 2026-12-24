import WeightedMatching.Tree.Columns

/-! The cost and cut inequalities for the same forest operator. -/
namespace WM.Tree
open Scale
noncomputable section

variable {ι V : Type} [DecidableEq ι] [DecidableEq V]
variable {D : Ends ι V} {l : List ι} {E : Finset ι} {w : Vec ι}

theorem unit_sum (x : Vec ι) {e : ι} (he : e ∈ E) :
    (∑ f ∈ E, x f * unit f e) = x e := by
  simp only [unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', if_pos he]

theorem column_sum (D : Ends ι V) (x : Vec ι) (hl : ∀ e ∈ l, e ∈ E) (i : V) :
    (∑ f ∈ E, x f * column D l f i) = interpolate D l x i := by
  induction l using List.reverseRecOn generalizing i with
  | nil => simp [column]
  | append_singleton l e ih =>
    have he := hl e (by simp)
    have hl' : ∀ f ∈ l, f ∈ E := fun _ h => hl _ (List.mem_append_left _ h)
    have hx := ih hl'
    unfold column at *
    simp only [interpolate_snoc,align]
    split
    · simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,hx,unit_sum x he]
    · exact hx i

theorem entry_sum (D : Ends ι V) (x : Vec ι) (hl : ∀ e ∈ l, e ∈ E) (e : ι) :
    (∑ f ∈ E, x f * entry D l e f) = D.B (interpolate D l x) e := by
  simp only [entry, Ends.B, mul_sub, Finset.sum_sub_distrib, column_sum D x hl]

theorem entry_exact (z : Vec V) (e : ι) (he : e ∈ l) :
    (∑ f ∈ l.toFinset, D.B z f * entry D l e f) = D.B z e := by
  rw [entry_sum D (D.B z) (fun _ h => List.mem_toFinset.mpr h),interpolate_exact z he]

theorem residual_sum (D : Ends ι V) (c : Vec ι) (z : Vec V) (e : ι) (he : e ∈ l) :
    (∑ f ∈ l.toFinset, (c f - D.B z f) * (unit f e - entry D l e f)) =
      c e - D.B (interpolate D l c) e := by
  let x : Vec ι := fun f => c f - D.B z f
  have aux : (∑ f ∈ l.toFinset, x f * entry D l e f) =
      D.B (interpolate D l c) e - D.B z e := by
    simp only [x,sub_mul,Finset.sum_sub_distrib,entry_exact z e he]
    rw [entry_sum D c (fun _ h => List.mem_toFinset.mpr h)]
  change (∑ f ∈ l.toFinset, x f * (unit f e - entry D l e f)) = _
  simp only [mul_sub, Finset.sum_sub_distrib, unit_sum x (List.mem_toFinset.mpr he), aux]
  unfold x
  ring

structure Order (l : List ι) (w : Vec ι) : Prop where
  unique : l.Nodup
  sorted : l.Pairwise fun e f => w f ≤ w e
  nonneg : ∀ e ∈ l, 0 ≤ w e

theorem residual_one (D : Ends ι V) (h : Order l w) (c : Vec ι) (z : Vec V)
    (e : ι) (he : e ∈ l) :
    w e * |c e - D.B (interpolate D l c) e| ≤
      norm l.toFinset w (fun f => c f - D.B z f) := by
  rw [← residual_sum D c z e he]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (h.nonneg _ he))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f hf => ?_
  rw [abs_mul, mul_left_comm, mul_comm (|c f - D.B z f|)]
  have hb := complement_weighted D h.unique h.sorted h.nonneg he (List.mem_toFinset.mp hf)
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

theorem price_bound (D : Ends ι V) (h : Order l w) (c : Vec ι) (z : Vec V) :
    norm l.toFinset w (fun e => c e - D.B (interpolate D l c) e) ≤
      (l.length : ℝ) * norm l.toFinset w (fun e => c e - D.B z e) := by
  simpa only [List.toFinset_card_of_nodup h.unique, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul l.toFinset
      (fun e => w e * |c e - D.B (interpolate D l c) e|)
      (norm l.toFinset w (fun e => c e - D.B z e))
      (fun e he => residual_one D h c z e (List.mem_toFinset.mp he))

theorem column_bound (D : Ends ι V) (h : Order l w) {f : ι} (hf : f ∈ l) :
    norm l.toFinset w (D.B (column D l f)) ≤ (l.length : ℝ) * w f := by
  simpa only [List.toFinset_card_of_nodup h.unique, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul l.toFinset (fun e => w e * |entry D l e f|) (w f)
      (fun _ he => entry_weighted D h.unique h.sorted h.nonneg (List.mem_toFinset.mp he) hf)

/-- The edge representation of the gain is used only for the proof.
At the root it is the difference between any perfect matching and w. -/
def Represented (D : Ends ι V) (E : Finset ι) (gain : Vec V → ℝ) :=
  ∃ a : Vec ι, ∀ z, gain z = dot E a (D.B z)

variable {gain : Vec V → ℝ}

theorem Represented.decompose (h : Represented D l.toFinset gain) (z : Vec V) :
    gain z = ∑ f ∈ l.toFinset, D.B z f * gain (column D l f) := by
  obtain ⟨a,ha⟩ := h
  simp only [ha,dot,Finset.mul_sum]
  rw [Finset.sum_comm (s := l.toFinset) (t := l.toFinset)]
  refine Finset.sum_congr rfl fun e he => ?_
  calc
    a e * D.B z e = a e * (∑ f ∈ l.toFinset, D.B z f * entry D l e f) := by
      rw [entry_exact z e (List.mem_toFinset.mp he)]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem cut_bound (ho : Order l w) (hr : Represented D l.toFinset gain)
    {g J : ℝ} (hj : 0 ≤ J) (hg : 0 ≤ g)
    (best : ∀ f ∈ l, J * |gain (column D l f)| ≤ g * norm l.toFinset w (D.B (column D l f)))
    (z : Vec V) :
    J * |gain z| ≤ l.length * g * norm l.toFinset w (D.B z) := by
  rw [hr.decompose z]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hj)
  unfold norm
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun f hf => ?_
  have he := List.mem_toFinset.mp hf
  have hb := (best f he).trans (mul_le_mul_of_nonneg_left (column_bound D ho he) hg)
  rw [abs_mul, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg (D.B z f))).trans_eq (by ring)

end
end WM.Tree
