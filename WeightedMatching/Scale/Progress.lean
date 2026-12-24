import WeightedMatching.Scale.Direction
import WeightedMatching.Scale.Log

/-! Equation (12) on actual, possibly rounded, increments with deletion. -/
namespace WM.Scale
noncomputable section

variable {ι P : Type} {G : System ι P} {X E H : Finset ι} {w x y : Vec ι}
variable {S T : State ι} {M K : ℝ} {q : Query P} {opt : P}

def change (S T : State ι) : Vec ι := fun e => T.s e - S.s e

theorem norm_error (h : ∀ e ∈ E, w e ≤ 4) (x y : Vec ι) :
    norm E w (fun e => x e - y e) ≤ 4 * l1 E (fun e => x e - y e) := by
  unfold norm l1
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ he => mul_le_mul_of_nonneg_right (h _ he) (abs_nonneg _))

theorem Valid.slope_norm (v : Valid G M K S) (x : Vec ι) :
    norm S.live S.u x ≤ (1 + eps K) * norm S.live S.w x := by
  unfold norm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith only [(abs_le.mp (v.rel i hi)).2]

theorem Step.scaled (h : Step G M K S T q H) (v : Valid G M K S)
    (hm : 65536 ≤ M) (hk : 1 ≤ K) (hkm : K ≤ M) :
    norm S.live S.u (change S T) ≤ 2 * eta K := by
  let d := target G K S q
  let r := change S T
  have ht : norm S.live S.u d ≤ (1 + eps K) * eta K :=
    (v.slope_norm _).trans (mul_le_mul_of_nonneg_left (norm_target h.answer hk h.positive)
      (by linarith [eps_pos hk]))
  have he : norm S.live S.u (fun e => r e - d e) ≤ 4 * tol M :=
    (norm_error (fun _ _ => slope_le _) r d).trans
      (mul_le_mul_of_nonneg_left h.error (by norm_num))
  have htr : norm S.live S.u r ≤ norm S.live S.u d + norm S.live S.u (fun e => r e - d e) := by
    unfold norm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (slope_pos _).le
    linarith only [abs_sub_abs_le_abs_sub (r i) (d i)]
  exact htr.trans ((add_le_add ht he).trans (scaled_err hm hk hkm))

theorem scaled_coord (hk : 1 ≤ K) (hs : norm S.live S.u (change S T) ≤ 2 * eta K)
    {e : ι} (he : e ∈ S.live) : S.u e * |change S T e| ≤ 1/2 := by
  have ht : S.u e * |change S T e| ≤ norm S.live S.u (change S T) :=
    Finset.single_le_sum (f := fun i => S.u i * |change S T i|)
      (fun i _ => mul_nonneg (slope_pos _).le (abs_nonneg _)) he
  linarith only [ht, hs, eta_le hk]

theorem Step.after (h : Step G M K S T q H) (v : Valid G M K S)
    (hm : 65536 ≤ M) (hk : 1 ≤ K) (hkm : K ≤ M)
    (hold : ∀ i ∈ G.edges, S.s i ≤ 5*M^4) :
    ∀ i ∈ G.edges, T.s i ≤ 5*M^4 := by
  intro i hi
  by_cases hl : i ∈ S.live
  · have hm' : 1 ≤ M := by linarith
    have hA : floorVal (S.s i) ≤ 3*M^4 :=
      max_le (v.before (by linarith) hk hl) (by linarith [one_le_pow₀ (n := 4) hm'])
    have hs := scaled_coord hk (h.scaled v hm hk hkm) hl
    have hmul := mul_le_mul_of_nonneg_right hs (floorVal_pos (S.s i)).le
    rw [mul_right_comm, State.u, slope_mul, one_mul] at hmul
    unfold change at hmul
    have hlo : S.s i ≤ floorVal (S.s i) := le_max_left _ _
    linarith only [hlo,hA,hmul, le_abs_self (T.s i - S.s i), show 0 ≤ M^4 by positivity]
  · rw [h.frozen i hl]
    exact hold _ hi

variable [DecidableEq ι]

def payoff (X : Finset ι) (s : Vec ι) (i : ι) := potential (s i) - indicator X i * s i
def phi (E X : Finset ι) (s : Vec ι) := ∑ i ∈ E, payoff X s i

theorem slope_diff_le (X : Finset ι) (S : State ι) (i : ι) :
    |S.u i - indicator X i| ≤ 5 := by
  have hp := slope_pos (S.s i)
  have hl := slope_le (S.s i)
  unfold State.u indicator
  rw [abs_le]
  split <;> constructor <;> linarith

theorem Step.linear_gain (h : Step G M K S T q H) (v : Valid G M K S)
    (hm : 0 < M) (hk : 1 ≤ K) (hc : Certified G X opt) (hx : X ⊆ S.live) :
    7/8 * eta K * delta K - 5 * tol M ≤
      dot S.live (fun i => S.u i - indicator X i) (change S T) := by
  have h1 := (target_progress v h.answer hm hk hc hx h.positive).2
  have h2 := dot_const_bound (E := S.live) (fun i _ => slope_diff_le X S i)
    (fun i => change S T i - target G K S q i)
  have h3 := (abs_le.mp (h2.trans (mul_le_mul_of_nonneg_left h.error
    (by norm_num : (0:ℝ) ≤ 5)))).1
  rw [dot_sub_right] at h3
  linarith only [h1,h3]

theorem payoff_gain (X : Finset ι) {i : ι} (hz : S.u i * |change S T i| ≤ 1/2) :
    (S.u i - indicator X i) * change S T i - 2 * (S.u i * |change S T i|)^2 ≤
      payoff X T.s i - payoff X S.s i := by
  have h := potential_step (t := S.s i) (r := change S T i) hz
  rw [show S.s i + change S T i = T.s i by unfold change; ring] at h
  unfold payoff State.u change
  unfold change at h
  linarith only [h]

theorem Step.phi_diff (h : Step G M K S T q H) (v : Valid G M K S) (X : Finset ι) :
    phi G.edges X T.s - phi G.edges X S.s =
      ∑ i ∈ S.live, (payoff X T.s i - payoff X S.s i) := by
  unfold phi
  rw [← Finset.sum_sub_distrib]
  symm
  exact Finset.sum_subset v.sub (fun i _ hi => by simp only [payoff,h.frozen i hi,sub_self])

/-- The potential increases *before* any reported edges are removed.
It is evaluated over the original edge set, including frozen coordinates. -/
theorem Step.progress (h : Step G M K S T q H) (v : Valid G M K S)
    (hm : 65536 ≤ M) (hk : 1 ≤ K) (hkm : K ≤ M)
    (hc : Certified G X opt) (hx : X ⊆ S.live) :
    eta K * delta K / 2 ≤ phi G.edges X T.s - phi G.edges X S.s := by
  have hs := h.scaled v hm hk hkm
  have hlin := h.linear_gain v (by linarith) hk hc hx
  have hsq : (∑ i ∈ S.live, (S.u i * |change S T i|)^2) ≤ (2 * eta K)^2 := by
    have hn : ∀ i ∈ S.live, 0 ≤ S.u i * |change S T i| :=
      fun _ _ => mul_nonneg (slope_pos _).le (abs_nonneg _)
    exact (Finset.sum_sq_le_sq_sum_of_nonneg hn).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg hn) hs 2)
  rw [h.phi_diff v]
  apply le_trans (progress_lower hm hk hkm)
  apply le_trans (sub_le_sub hlin (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 2)))
  unfold dot
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun _ hi => payoff_gain X (scaled_coord hk hs hi)

end
end WM.Scale
