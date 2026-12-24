import WeightedMatching.Driver.Free

/-! Lifting the time bound from feasible simple graphs to
the two optimization problems on the original edge list. -/
namespace WM
open Machine

theorem Solves.weaken {σ : Type} {f : FullFn σ} {p : Cmd ℝ f} {b d : Bound}
    (h : Solves p b) (hd : ∀ G : Instance ℝ, b G.n G.m ≤ d G.n G.m) : Solves p d := by
  intro G s
  obtain ⟨r,⟨he,hc,ht⟩,_⟩ := h G s
  exact ⟨r,⟨he,hc,ht.trans (hd G)⟩,fun y hy => hy.1.symm.trans he⟩

namespace Driver

theorem mirror_rate (G : Instance ℝ) : rate (2*G.n) (4*G.m) ≤ 16*rate G.n G.m := by
  have hs : Nat.sqrt (min (2*G.n) (2*(4*G.m))) < 2*(Nat.sqrt (min G.n (2*G.m))+1) := by
    apply Nat.sqrt_lt.mpr
    have hn := Nat.lt_succ_sqrt (min G.n (2*G.m))
    simp only [Nat.succ_eq_add_one] at hn
    rw [show ∀ x : ℕ, 2*x*(2*x) = 4*(x*x) by intro x; ring]
    omega
  have h := Nat.mul_le_mul_left (4*G.m) hs.le
  have h' := HK.edges_sqrt G
  unfold rate
  ring_nf at h h' ⊢
  omega

theorem fast_spec {σ : Type} {f : RedFn σ} {p : Cmd ℝ f} {C : ℕ} (h : Fast p C) :
    Solves (P.both (P.perfect p))
      (fun n m => (17*(4*C+121000)+3000)*rate n m) := by
  have hi : Increasing (fun n m => 4*C*rate n m) :=
    fun _ _ _ _ hn hm => Nat.mul_le_mul_left _ (rate_mono _ _ _ _ hn hm)
  apply (both_spec (perfect_spec h.reduces hi) (overhead_mono hi)).weaken
  intro G
  have h1 : G.m + 1 ≤ rate G.n G.m := by
    have := HK.edges_sqrt G
    unfold rate
    omega
  have h2 := Nat.mul_le_mul_left (4*C+121000) (mirror_rate G)
  have h3 := Nat.mul_le_mul_left 3000 h1
  unfold bothBound overhead
  ring_nf at h2 h3 ⊢
  omega

end Driver

end WM
