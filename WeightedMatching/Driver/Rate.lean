import WeightedMatching.Driver.Perfect

/-! Numerical part of the reduction from the internal m^(5/4) bound
to the original m sqrt(n) bound. The fourth power avoids rounding
real exponents in the machine model. -/
namespace WM.Driver
open Machine

variable {σ : Type} {f : RedFn σ}

def Fast (p : Cmd ℝ f) (C : ℕ) : Prop :=
  ∀ (G : Instance ℝ) (M : Edges ℝ), Simple G → Perfect G M → ∀ s,
    Reduced G (f (G.input,M) s).1 ∧
      (p.time (G.input,M) s)^4 ≤ C^4 * (G.m+1)^5

theorem vertex_count {G : Instance ℝ} {M : Edges ℝ} (hm : Perfect G M) : G.n ≤ 2*G.m := by
  obtain ⟨hl,hr⟩ := hm.toMatching.perfect_iff.mp hm
  have he := hm.toMatching.length_le_edges
  unfold Instance.n Instance.m
  omega

theorem fourth {G : Instance ℝ} {M : Edges ℝ} (hs : Simple G) (hm : Perfect G M)
    {u C : ℕ} (ht : u^4 ≤ C^4 * (G.m+1)^5) : u ≤ 4*C*rate G.n G.m := by
  have hm' : G.m ≤ G.n * G.n :=
    hs.card.trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  have hn := Nat.lt_succ_sqrt G.n
  have he : G.m+1 ≤ (G.n.sqrt+1)^4 := by
    rw [show (G.n.sqrt+1)^4 =
      (G.n.sqrt.succ * G.n.sqrt.succ)*(G.n.sqrt.succ * G.n.sqrt.succ) by simp only [Nat.succ_eq_add_one]; ring]
    exact lt_of_le_of_lt hm' (Nat.mul_self_lt_mul_self hn)
  have hp : u^4 ≤ (C*((G.m+1)*(G.n.sqrt+1)))^4 := by
    apply ht.trans
    rw [mul_pow,mul_pow,pow_succ (G.m+1) 4]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)
  have hl : u ≤ C*((G.m+1)*(G.n.sqrt+1)) := by
    by_contra! hn
    exact (Nat.pow_lt_pow_left hn (by decide : 4 ≠ 0)).not_ge hp
  apply hl.trans
  have hx : (G.m+1)*(G.n.sqrt+1) ≤ 4*rate G.n G.m := by
    have := vertex_count hm
    have := Nat.sqrt_le_self G.n
    have hsqrt := HK.edges_sqrt G
    unfold rate
    rw [min_eq_left (vertex_count hm)] at hsqrt ⊢
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  exact (Nat.mul_le_mul_left C hx).trans_eq (by ring)

theorem Fast.reduces {p : Cmd ℝ f} {C : ℕ} (h : Fast p C) :
    Reduces p (fun n m => 4*C*rate n m) := by
  intro G M hs hm s
  obtain ⟨hh,ht⟩ := h G M hs hm s
  exact ⟨hh,fourth hs hm ht⟩

end WM.Driver
