import WeightedMatching.Scale.Barrier

/-!
# Preservation and termination (§2.4)
Each finite trace can use different query answers and report sets.
Only the parameter K stays fixed. The bound applies before imposing fuel.
-/
namespace WM.Scale
noncomputable section

variable {ι P : Type} {G : System ι P} {E H X Y : Finset ι} {S T : State ι}
variable {L M K j : ℕ} {p : P} {q : Query P}

def stopBound (L M K : ℕ) := 1 + 2^15 * K^4 * M * (1 + 7*L)

theorem Setup.stop_le (b : Setup G L M K) : stopBound L M K ≤ M^8 := by
  have hm : 1 ≤ M := by have := b.largeM; omega
  have hpow := Nat.pow_le_pow_left b.cap 4
  have h15 : 2^15 ≤ M := by have := b.largeM; omega
  have ht : 2^15 * K^4 * M * (1+7*L) ≤ M * M^4 * M * M :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul h15 hpow)) b.log_bound.le
  have hs : M^7 < M^8 := by
    rw [show 8 = 7+1 by rfl, pow_succ]
    exact lt_mul_of_one_lt_right (by positivity) (by have := b.largeM; omega)
  rw [show M * M^4 * M * M = M^7 by ring] at ht
  unfold stopBound
  omega

inductive Reach (G : System ι P) (M K : ℕ) : ℕ → State ι → Prop where
  | start : Reach G M K 0 (State.start G)
  | next {j S T q H} : Reach G M K j S → Step G M K S T q H → Reach G M K (j+1) T

variable [DecidableEq ι]

structure Invariant (G : System ι P) (M K j : ℕ) (S : State ι) : Prop where
  valid : Valid G M K S
  box : ∀ e ∈ G.edges, S.s e ≤ 5*(M:ℝ)^4
  preserved : ∀ X p, Certified G X p →
    X ⊆ S.live ∧ -(X.card:ℝ) + j * (eta K * delta K / 2) ≤ phi G.edges X S.s

theorem Invariant.start (b : Setup G L M K) :
    Invariant G M K 0 (State.start G) := by
  have hm : (1:ℝ) ≤ M := by linarith [b.largeR]
  refine ⟨Valid.begin G hm b.oneR, ?_, ?_⟩
  · intro e _
    change 1 ≤ 5*(M:ℝ)^4
    linarith [one_le_pow₀ (n := 4) hm]
  · intro Z z hz
    refine ⟨hz.full.sub, ?_⟩
    simp only [State.start, phi_initial hz.full.sub, Nat.cast_zero, zero_mul, add_zero, le_refl]

theorem Invariant.next (b : Setup G L M K) (v : Invariant G M K j S)
    (h : Step G M K S T q H) : Invariant G M K (j+1) T := by
  have hb := h.after v.valid b.largeR b.oneR b.capR v.box
  refine ⟨h.valid, hb, ?_⟩
  intro Z z hz
  obtain ⟨hx,hphi⟩ := v.preserved Z z hz
  have hp := h.progress v.valid b.largeR b.oneR b.capR hz hx
  have hnew : -(Z.card:ℝ) + ↑(j+1) * (eta K * delta K / 2) ≤ phi G.edges Z T.s := by
    push_cast
    linarith only [hp,hphi]
  have hlow : -(M:ℝ) ≤ phi G.edges Z T.s := by
    apply le_trans _ hnew
    apply le_add_of_le_of_nonneg (neg_le_neg (b.full_small hz.full))
    have he := eta_pos b.oneR
    have hd := delta_pos b.oneR
    positivity
  have hs := protect b hb hlow hz.full.sub
  exact ⟨fun e he => (h.survivors e).mpr
    ⟨hx he, Or.inr ((hs _ he).le.trans b.sq_le)⟩, hnew⟩

theorem Reach.invariant (h : Reach G M K j S) (b : Setup G L M K) :
    Invariant G M K j S := by
  induction h with
  | start => exact Invariant.start b
  | next _ hs ih => exact Invariant.next b ih hs

theorem Reach.keep (h : Reach G M K j S) (b : Setup G L M K) (hc : Certified G X p) :
    X ⊆ S.live := ((h.invariant b).preserved X p hc).1

theorem Reach.bound (h : Reach G M K j S) (b : Setup G L M K) (hc : Certified G X p) :
    j < stopBound L M K := by
  have v := h.invariant b
  have hlo := (v.preserved _ _ hc).2
  have hup := phi_upper b v.box X
  have hi : (j:ℝ) * (eta K * delta K / 2) ≤ (M:ℝ) * (1 + 7*L) := by
    linarith only [b.full_small hc.full,hlo,hup]
  have hk : (0:ℝ) < K := by linarith [b.oneR]
  have hrec : (eta K * delta K / 2) * (2^15 * (K:ℝ)^4) = 1 := by
    unfold eta delta
    field_simp
    ring
  have hl : (j:ℝ) ≤ 2^15 * (K:ℝ)^4 * M * (1 + 7*L) := by
    calc
      _ = (j:ℝ) * (eta K * delta K / 2) * (2^15 * (K:ℝ)^4) := by rw [mul_assoc,hrec,mul_one]
      _ ≤ (M:ℝ) * (1 + 7*L) * (2^15 * (K:ℝ)^4) :=
        mul_le_mul_of_nonneg_right hi (by positivity)
      _ = _ := by ring
  have hn : j ≤ 2^15 * K^4 * M * (1 + 7*L) := by exact_mod_cast hl
  unfold stopBound
  omega

omit [DecidableEq ι] in
theorem Full.equal_cost (hx : Full G X) (hy : Full G Y) (p : P)
    (zx : ∀ e ∈ X, G.res p e = 0) (zy : ∀ e ∈ Y, G.res p e = 0) :
    (∑ e ∈ X, G.cost e) = ∑ e ∈ Y, G.cost e := by
  have hx' := (hx.sum_res (p := p)).symm.trans (Finset.sum_eq_zero zx)
  have hy' := (hy.sum_res (p := p)).symm.trans (Finset.sum_eq_zero zy)
  exact (sub_eq_zero.mp hx').trans (sub_eq_zero.mp hy').symm

theorem Reach.stop (h : Reach G M K j S) (b : Setup G L M K)
    (hc : Certified G X p) (a : Answer G K S q) (hz : q.gamma = 0)
    (hy : Full G Y) (hs : Y ⊆ S.live) :
    (∑ e ∈ Y, G.cost e) = ∑ e ∈ X, G.cost e := by
  have hz' := a.price.zero ((h.invariant b).valid.pos b.pos) hz
  exact hy.equal_cost hc.full q.p (fun e he => hz' e (hs he))
    (fun e he => hz' e (h.keep b hc he))

end
end WM.Scale
