import WeightedMatching.Scale.Constants

/-! Progress of the exact target increment. Both branches of (9) are proved
from (2), (3) and the old coefficient bounds. -/
namespace WM.Scale
noncomputable section

variable {ι P : Type} {G : System ι P} {E X : Finset ι} {w : Vec ι}
variable {S : State ι} {M K : ℝ} {q : Query P} {p d opt : P} {gamma J : ℝ}

theorem PriceSpec.nonneg (h : PriceSpec G E w K p gamma)
    (hw : ∀ e ∈ E, 0 ≤ w e) : 0 ≤ gamma :=
  (norm_nonneg hw _).trans h.upper

theorem PriceSpec.zero (h : PriceSpec G E w K p gamma)
    (hw : ∀ e ∈ E, 0 < w e) (hz : gamma = 0) : ∀ e ∈ E, G.res p e = 0 := by
  have h0 : norm E w (G.res p) = 0 :=
    le_antisymm (h.upper.trans_eq hz) (norm_nonneg (fun _ he => (hw _ he).le) _)
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg
    (fun e he => mul_nonneg (hw e he).le (abs_nonneg (G.res p e)))).mp h0
  intro e he
  exact abs_eq_zero.mp ((mul_eq_zero.mp (hsum e he)).resolve_left (hw e he).ne')

theorem CutSpec.small (hc : CutSpec G E w K d J) (hk : 1 ≤ K)
    (hw : ∀ e ∈ E, 0 ≤ w e) (hd : G.gain E w d < delta K * J) (z : P) :
    |G.gain E w z| ≤ K * delta K * norm E w (G.B z) := by
  apply le_of_mul_le_mul_left _ hc.pos
  apply (hc.approx z).trans
  calc
    _ ≤ K * (delta K * J) * norm E w (G.B z) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd.le (by linarith)) (norm_nonneg hw _)
    _ = _ := by ring

theorem norm_target (ha : Answer G K S q) (hk : 1 ≤ K) (hg : 0 < q.gamma) :
    norm S.live S.w (target G K S q) ≤ eta K := by
  have hp := ha.cut.pos
  have ht := eta_pos hk
  unfold target
  split
  · rw [norm_scale, abs_neg, abs_of_pos (div_pos ht hp)]
    exact (mul_le_mul_of_nonneg_left ha.cut.upper (div_pos ht hp).le).trans_eq
      (div_mul_cancel₀ _ hp.ne')
  · rw [norm_scale, abs_of_pos (div_pos ht hg)]
    exact (mul_le_mul_of_nonneg_left ha.price.upper (div_pos ht hg).le).trans_eq
      (div_mul_cancel₀ _ hg.ne')

variable [DecidableEq ι]

theorem Full.gain_eq (h : Full G X) (hx : X ⊆ E) (w : Vec ι) (z : P) :
    G.gain E w z = dot E (fun e => indicator X e - w e) (G.B z) := by
  rw [dot_sub_left, dot_indicator hx, h.balance]
  rfl

theorem Certified.residual_eq (h : Certified G X opt)
    (he : E ⊆ G.edges) (hx : X ⊆ E) (w : Vec ι) :
    dot E (fun e => w e - indicator X e) (G.res opt) = norm E w (G.res opt) := by
  rw [dot_sub_left, dot_indicator hx, Finset.sum_eq_zero h.zero, sub_zero]
  exact Finset.sum_congr rfl fun _ ha => by rw [abs_of_nonneg (h.nonneg _ (he ha))]

/-- Equation (11) before applying the cut estimate. -/
theorem Certified.decompose (h : Certified G X opt) (he : E ⊆ G.edges) (hx : X ⊆ E)
    (p : P) (w : Vec ι) :
    ∃ z, (∀ e, G.B z e = G.res p e - G.res opt e) ∧
      dot E (fun e => w e - indicator X e) (G.res p) =
        norm E w (G.res opt) - G.gain E w z := by
  obtain ⟨z,hz⟩ := G.diff opt p
  have eq : G.B z = fun e => G.res p e - G.res opt e := by
    funext e
    unfold System.res
    rw [hz]
    ring
  refine ⟨z,fun e => congrFun eq e,?_⟩
  rw [← h.residual_eq he hx, h.full.gain_eq hx, eq, dot_sub_right,
    dot_sub_left, dot_sub_left, dot_sub_left, dot_sub_left]
  ring

theorem cut_progress (v : Valid G M K S) (ha : Answer G K S q)
    (hk : 1 ≤ K) (h : Full G X) (hx : X ⊆ S.live)
    (hd : delta K * q.J ≤ G.gain S.live S.w q.d) :
    7/8 * delta K * q.J ≤
      -dot S.live (fun e => S.u e - indicator X e) (G.B q.d) := by
  have hb := (abs_le.mp (dot_rel v.rel (G.B q.d))).2
  have hu := mul_le_mul_of_nonneg_left ha.cut.upper (eps_pos hk).le
  rw [h.gain_eq hx, dot_sub_left] at hd
  rw [dot_sub_left] at hb ⊢
  unfold eps at hu hb
  linarith only [hd,hb,hu]

theorem price_progress (v : Valid G M K S) (ha : Answer G K S q)
    (hm : 0 < M) (hk : 1 ≤ K) (h : Certified G X opt) (hx : X ⊆ S.live)
    (hd : G.gain S.live S.w q.d < delta K * q.J) :
    7/8 * delta K * q.gamma ≤
      dot S.live (fun e => S.u e - indicator X e) (G.res q.p) := by
  have hw := v.nonneg hm
  obtain ⟨z,hz,hdot⟩ := h.decompose v.sub hx q.p S.w
  have hg := ha.cut.small hk hw hd z
  have hnorm : norm S.live S.w (G.B z) ≤ norm S.live S.w (G.res opt) + q.gamma := by
    rw [funext hz, add_comm]
    exact (norm_sub hw _ _).trans (add_le_add_right ha.price.upper _)
  have hlim := hg.trans (mul_le_mul_of_nonneg_left hnorm
    (mul_nonneg (by linarith) (delta_pos hk).le))
  have hs := scale_gain hk (ha.price.nonneg hw) (ha.price.approx opt) hlim
  have hrel := (abs_le.mp (dot_rel v.rel (G.res q.p))).1
  have hub := mul_le_mul_of_nonneg_left ha.price.upper (eps_pos hk).le
  rw [dot_sub_left] at hrel hdot ⊢
  linarith only [hs,hrel,hdot,hub]

/-- The two inequalities in (9), for every certified optimum that survives. -/
theorem target_progress (v : Valid G M K S) (ha : Answer G K S q)
    (hm : 0 < M) (hk : 1 ≤ K) (h : Certified G X opt) (hx : X ⊆ S.live)
    (hg : 0 < q.gamma) :
    norm S.live S.w (target G K S q) ≤ eta K ∧
    7/8 * eta K * delta K ≤
      dot S.live (fun e => S.u e - indicator X e) (target G K S q) := by
  refine ⟨norm_target ha hk hg,?_⟩
  unfold target
  split
  · rename_i hd
    have ht := cut_progress v ha hk h.full hx hd
    have hj := ha.cut.pos
    rw [dot_scale, neg_mul, ← mul_neg]
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (div_pos (eta_pos hk) hj).le)
    exact le_of_eq (by field_simp)
  · rename_i hd
    have ht := price_progress v ha hm hk h hx (lt_of_not_ge hd)
    rw [dot_scale]
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (div_pos (eta_pos hk) hg).le)
    exact le_of_eq (by field_simp)

end
end WM.Scale
