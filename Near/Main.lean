import Near.Binary
import Near.Certified
import Near.Trace.Invariance

/-!
# Strongly polynomial near-linear weighted bipartite matching

For each positive real ε there is one fixed program. In particular
none of the compiler parameters depend on the input or its precision.
-/
namespace WM
open Machine
open Bits (embed digits inputBits)

namespace Near
open Bits
theorem traces (t : Plan) (G : Instance ℝ) (u v : Memory) :
    (program t).trace G.input u = (program t).trace G.input v := by
  obtain ⟨_,h⟩ := solves t
  exact both_trace h G u v

theorem intermediate {t : Plan} {g : Grade} {C : ℕ}
    (hs : SafeM (program t) Grade.bot g) (H : Instance ℚ) {s : Memory}
    (hi : ok (initial H) Grade.bot s)
    (ht : Cost t.p C (embed H).m ((program t).observe (embed H).input s).time) :
    ∀ x ∈ (program t).trace (embed H).input s, Encoded (exponent C (inputBits H)) x := by
  exact intermediateOn t.ppos hs H hi ht

/-- A fixed two-pass program works for every ε allowed by its plan. -/
theorem for_plan (t : Plan) :
    ∃ C : ℕ, 0 < C ∧ ∀ ε : ℝ, 1 ≤ ((4*t.k:ℕ):ℝ)*ε →
      ∀ G : Instance ℝ, ∃! r : Run (Answers ℝ),
        (∀ s : Near.Memory, (program t).observe G.input s = r) ∧
        (r.val.1 = none ↔ ¬ ∃ M, Perfect G M) ∧
        (∀ M, r.val.1 = some M → Perfect G M ∧
          ∀ P, Perfect G P → total wt M ≤ total wt P) ∧
        Matching G.edges r.val.2 ∧
        (∀ P, Matching G.edges P → total wt P ≤ total wt r.val.2) ∧
        (r.time : ℝ) ≤ (C : ℝ) * (1 + (G.m : ℝ)^(1 + ε)) ∧
        (∀ s u : Near.Memory, (program t).trace G.input s = (program t).trace G.input u) ∧
        (∀ s : Near.Memory, ((program t).trace G.input s).length ≤ 3*r.time) ∧
        (∀ H : Instance ℚ, G = embed H → ∀ s : Near.Memory, ∀ x ∈ (program t).trace G.input s,
          ∃ q : ℚ, (q : ℝ) = x ∧
            1 + digits q.num.natAbs + digits q.den ≤ 2*Near.exponent C (inputBits H) + 3) := by
  obtain ⟨B,h⟩ := Near.program_spec t
  refine ⟨4*(B+1),by omega,fun ε hp G => ?_⟩
  obtain ⟨he,⟨⟨hn,hm⟩,ha,hb⟩,ht⟩ := h G Near.blank
  refine ⟨(Near.program t).observe G.input Near.blank,
    ⟨he,hn,hm,ha,hb,?_,Near.traces t G,?_,?_⟩,fun _ hy => (hy.1 Near.blank).symm⟩
  · exact (ht.enlarge (Nat.le_succ B)).real t.ppos hp
  · intro s
    rw [← he s]
    exact Cmd.trace_length (Near.program t) _ _
  · rintro H rfl s x hx
    rw [Near.traces t (embed H) s Near.blank] at hx
    exact Near.reduced_bits (Near.intermediate (Near.certified t) H (Near.blank_ok _)
      (ht.enlarge (show B ≤ 4*(B+1) by omega)) x hx)

end Near

theorem weighted_bipartite_matching_near_linear :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, 0 < C ∧
      ∃ (f : FullFn Near.Memory) (p : Cmd ℝ f),
      ∀ G : Instance ℝ, ∃! r : Run (Answers ℝ),
        (∀ s : Near.Memory, p.observe G.input s = r) ∧
        (r.val.1 = none ↔ ¬ ∃ M, Perfect G M) ∧
        (∀ M, r.val.1 = some M → Perfect G M ∧
          ∀ P, Perfect G P → total wt M ≤ total wt P) ∧
        Matching G.edges r.val.2 ∧
        (∀ P, Matching G.edges P → total wt P ≤ total wt r.val.2) ∧
        (r.time : ℝ) ≤ (C : ℝ) * (1 + (G.m : ℝ)^(1 + ε)) ∧
        (∀ s u : Near.Memory, p.trace G.input s = p.trace G.input u) ∧
        (∀ s : Near.Memory, (p.trace G.input s).length ≤ 3*r.time) ∧
        (∀ H : Instance ℚ, G = embed H → ∀ s : Near.Memory, ∀ x ∈ p.trace G.input s,
          ∃ q : ℚ, (q : ℝ) = x ∧
            1 + digits q.num.natAbs + digits q.den ≤ 2*Near.exponent C (inputBits H) + 3) := by
  intro ε hε
  obtain ⟨k,hk,hp⟩ := Near.Cost.choose hε
  let t : Near.Plan := ⟨k,hk⟩
  obtain ⟨C,hC,h⟩ := Near.for_plan t
  exact ⟨C,hC,_,Near.program t,h ε hp⟩

end WM
