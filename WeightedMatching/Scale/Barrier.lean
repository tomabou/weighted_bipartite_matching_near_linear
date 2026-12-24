import WeightedMatching.Scale.Progress

/-! A barrier argument protects all initial optima simultaneously. -/
namespace WM.Scale
noncomputable section
variable {ι P : Type} {G : System ι P} {X E : Finset ι}
variable {L M K : ℕ} {S : State ι} {s : Vec ι} {i : ι}

structure Setup (G : System ι P) (L M K : ℕ) : Prop where
  large : 16 ≤ L
  size : M = 2^L
  card : G.edges.card ≤ M
  one : 1 ≤ K
  cap : K ≤ M

namespace Setup

theorem largeM (b : Setup G L M K) : 65536 ≤ M := by
  rw [b.size]
  exact (show 65536 = (2:ℕ)^16 by rfl).le.trans (Nat.pow_le_pow_right (by omega) b.large)

theorem largeR (b : Setup G L M K) : (65536 : ℝ) ≤ M := by exact_mod_cast b.largeM
theorem pos (b : Setup G L M K) : (0:ℝ) < M := by linarith [b.largeR]
theorem oneR (b : Setup G L M K) : (1:ℝ) ≤ K := by exact_mod_cast b.one
theorem capR (b : Setup G L M K) : (K:ℝ) ≤ M := by exact_mod_cast b.cap
theorem sizeR (b : Setup G L M K) : (M:ℝ) = 2^L := by exact_mod_cast b.size
theorem cardR (b : Setup G L M K) : (G.edges.card:ℝ) ≤ M := by exact_mod_cast b.card
theorem full_small (b : Setup G L M K) (h : Full G X) : (X.card:ℝ) ≤ M := by
  exact_mod_cast (Finset.card_le_card h.sub).trans b.card

theorem log_bound (b : Setup G L M K) : 1 + 7*L < M := by
  suffices ∀ t : ℕ, 16 ≤ t → 1 + 7*t < 2^t by rw [b.size]; exact this L b.large
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

theorem log_boundR (b : Setup G L M K) : 1 + 7*(L:ℝ) < M := by exact_mod_cast b.log_bound

theorem gap (b : Setup G L M K) : M * (7*(L:ℝ)) + M < (M:ℝ)^2 := by
  linarith only [mul_lt_mul_of_pos_left b.log_boundR b.pos]

theorem sq_le (b : Setup G L M K) : (M:ℝ)^2 ≤ (M:ℝ)^4 :=
  pow_le_pow_right₀ (by linarith [b.largeR]) (by norm_num)

end Setup
 
variable [DecidableEq ι]

theorem phi_initial (h : X ⊆ E) : phi E X (fun _ => 1) = -(X.card:ℝ) := by
  have hd := dot_indicator h (fun _ => 1)
  simp only [dot, mul_one, Finset.sum_const, nsmul_eq_mul] at hd
  simp only [phi, payoff, potential_one, zero_sub, mul_one, Finset.sum_neg_distrib]
  rw [hd]

theorem payoff_upper (b : Setup G L M K) (ht : s i ≤ 5*(M:ℝ)^4)
    (X : Finset ι) : payoff X s i ≤ 7 * (L:ℝ) := by
  by_cases hx : i ∈ X
  · simp only [payoff, indicator, if_pos hx, one_mul]
    exact (potential_minus _).trans (by linarith [show 0 ≤ (L:ℝ) by positivity])
  · simp only [payoff, indicator, if_neg hx, zero_mul, sub_zero]
    exact potential_upper b.large b.sizeR ht

theorem phi_upper (b : Setup G L M K) (hs : ∀ e ∈ G.edges, s e ≤ 5*(M:ℝ)^4)
    (X : Finset ι) : phi G.edges X s ≤ (M:ℝ) * (7*L) := by
  apply (Finset.sum_le_card_nsmul G.edges (payoff X s) (7*(L:ℝ))
    (fun e he => payoff_upper b (hs e he) X)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right b.cardR (by positivity)

theorem payoff_lower (b : Setup G L M K) (hs : ∀ e ∈ G.edges, s e ≤ 5*(M:ℝ)^4)
    (hphi : -(M:ℝ) ≤ phi G.edges X s) (hi : i ∈ G.edges) :
    7 * (L:ℝ) - (M:ℝ)^2 < payoff X s i := by
  have hsum := Finset.single_le_sum
    (f := fun e => 7 * (L:ℝ) - payoff X s e)
    (fun e he => sub_nonneg.mpr (payoff_upper b (hs e he) X)) hi
  rw [Finset.sum_sub_distrib, Finset.sum_const,nsmul_eq_mul] at hsum
  have le := mul_le_mul_of_nonneg_right b.cardR (show 0 ≤ 7 * (L:ℝ) by positivity)
  unfold phi at hphi
  linarith only [hsum,le,hphi,b.gap]

theorem protect (b : Setup G L M K) (hs : ∀ e ∈ G.edges, s e ≤ 5*(M:ℝ)^4)
    (hphi : -(M:ℝ) ≤ phi G.edges X s) (hx : X ⊆ G.edges) :
    ∀ i ∈ X, s i < (M:ℝ)^2 := by
  intro e he
  have hu := potential_upper b.large b.sizeR (hs _ (hx he))
  have hl := payoff_lower b hs hphi (hx he)
  simp only [payoff, indicator, if_pos he, one_mul] at hl
  linarith only [hu,hl]

end
end WM.Scale
