import BitBound.Input
import BitBound.Traffic
import BitBound.Certified

/-!
# Final theorem including intermediate binary lengths

The algorithm operates on exact reals. For rational inputs we additionally
bound the numerators and denominators of every number in the arithmetic
trace by a single polynomial number of bits. This strengthens the uniform
operation bound. It does not change the unit-cost model.
-/
namespace WM
open Machine
namespace Bits

/-- A polynomial in the total input length, with the same uniform
operation-count constant as in the main theorem. -/
def exponent (C B : ℕ) := 2 * (2 * (B + C*(1 + 2*B^2) + 1))^9

theorem intermediate {C : ℕ} (h : Solves program (fun n m => C*rate n m))
    (H : Instance ℚ) :
    ∀ x ∈ program.trace (embed H).input blank, Encoded (exponent C (inputBits H)) x := by
  obtain ⟨g,hs⟩ := certified
  obtain ⟨v,hv,_⟩ := hs (initial H) (embed H).input blank ⟨input_ok H,blank_ok _⟩
  obtain ⟨r,⟨he,_,ht⟩,_⟩ := h (embed H) blank
  subst r
  have hr : rate (embed H).n (embed H).m ≤ 1 + 2*(inputBits H)^2 :=
    (rate_le_edges _ _).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (edgeCount H) _)) _)
  have hv' : v.t ≤ inputBits H + C*(1 + 2*(inputBits H)^2) :=
    hv.bound.trans (Nat.add_le_add_left (ht.trans (Nat.mul_le_mul_left C hr)) _)
  intro x hx
  exact (hv.seen x hx).encoded (Nat.mul_le_mul_left 2 (size.mono hv' (le_refl cap)))

end Bits
open Bits

/-- 一つの決定的プログラムと一つの定数。任意実入力に対する停止、
解の正当性、作業領域に依存しない結果と操作数、一様な時間上界、
および有理入力の算術中間値の符号長上界を同時に与える。 -/
theorem weighted_bipartite_matching_full :
    ∃ C : ℕ, 0 < C ∧ ∃ (f : FullFn Work) (p : Cmd ℝ f),
      ∀ G : Instance ℝ, ∃! r : Run (Answers ℝ),
        (∀ s : Work, p.observe G.input s = r) ∧
        (r.val.1 = none ↔ ¬ ∃ M, Perfect G M) ∧
        (∀ M, r.val.1 = some M → Perfect G M ∧
          ∀ P, Perfect G P → total wt M ≤ total wt P) ∧
        Matching G.edges r.val.2 ∧
        (∀ P, Matching G.edges P → total wt P ≤ total wt r.val.2) ∧
        r.time ≤ C * (1 + G.m * Nat.sqrt G.n) ∧
        (∀ s : Work, (p.trace G.input s).length ≤ 3*r.time) ∧
        (∀ H : Instance ℚ, G = embed H → ∀ x ∈ p.trace G.input blank,
          Encoded (exponent C (inputBits H)) x) := by
  obtain ⟨C,hC,h⟩ := program_spec
  refine ⟨C,hC,_,program,fun G => ?_⟩
  obtain ⟨r,⟨he,hn,hp,hm,hb,ht⟩,_⟩ := h.observe scratch_independent G
  refine ⟨r,⟨he,hn,hp,hm,hb,ht,?_,?_⟩,fun _ hy => (hy.1 blank).symm.trans (he blank)⟩
  · intro s
    rw [← he s]
    exact Cmd.trace_length program _ _
  rintro H rfl
  exact intermediate h H

end WM
