import BinaryNear.Certified

/-!
# Strongly polynomial near-linear weighted bipartite matching

All auxiliary objectives in the isolation loop use only zero and one.
For each positive real ε there is one fixed program. In particular
none of the compiler parameters depend on the input or its precision.
-/
namespace WM
open Machine
open Bits (embed digits inputBits)

namespace BinaryNear

/-- All secondary objective coefficients used on the isolation pass are binary. -/
theorem binary_costs (q : ℕ) (t : Trial) (z : Split) :
    ∀ e ∈ prices q t z, wt e = 0 ∨ wt e = 1 := by
  intro e he
  rcases List.mem_append.mp he with hf|hr
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
    exact Or.inl rfl
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
    change color q t a = 0 ∨ color q t a = 1
    unfold color
    split <;> simp

/-- The program and constant are fixed by the plan. There is no graph-dependent
choice, even of a constant for the finitely many exceptional size levels. -/
theorem for_plan (t : Near.Plan) :
    ∃ C : ℕ, 0 < C ∧ ∀ ε : ℝ, 1 ≤ ((4*t.k:ℕ):ℝ)*ε →
      ∀ G : Instance ℝ, ∃! r : Run (Answers ℝ),
        (∀ s : Near.Memory, (binaryProgram t).observe G.input s = r) ∧
        (r.val.1 = none ↔ ¬ ∃ M, Perfect G M) ∧
        (∀ M, r.val.1 = some M → Perfect G M ∧
          ∀ P, Perfect G P → total wt M ≤ total wt P) ∧
        Matching G.edges r.val.2 ∧
        (∀ P, Matching G.edges P → total wt P ≤ total wt r.val.2) ∧
        (r.time : ℝ) ≤ (C : ℝ) * (1 + (G.m : ℝ)^(1 + ε)) ∧
        (∀ s u : Near.Memory, (binaryProgram t).trace G.input s = (binaryProgram t).trace G.input u) ∧
        (∀ s : Near.Memory, ((binaryProgram t).trace G.input s).length ≤ 3*r.time) ∧
        (∀ H : Instance ℚ, G = embed H → ∀ s : Near.Memory, ∀ x ∈ (binaryProgram t).trace G.input s,
          ∃ q : ℚ, (q : ℝ) = x ∧
            1 + digits q.num.natAbs + digits q.den ≤ 2*Near.exponent C (inputBits H) + 3) := by
  obtain ⟨B,h⟩ := BinaryNear.program_spec t
  refine ⟨4*(B+1),by omega,fun ε hp G => ?_⟩
  obtain ⟨he,⟨⟨hn,hm⟩,ha,hb⟩,ht⟩ := h G Near.blank
  refine ⟨(BinaryNear.binaryProgram t).observe G.input Near.blank,
    ⟨he,hn,hm,ha,hb,?_,BinaryNear.traces t G,?_,?_⟩,fun _ hy => (hy.1 Near.blank).symm⟩
  · exact (ht.enlarge (Nat.le_succ B)).real t.ppos hp
  · intro s
    rw [← he s]
    exact Cmd.trace_length (BinaryNear.binaryProgram t) _ _
  · rintro H rfl s x hx
    rw [BinaryNear.traces t (embed H) s Near.blank] at hx
    exact Near.reduced_bits (BinaryNear.intermediate (t:=t) H (Near.blank_ok _)
      (ht.enlarge (show B ≤ 4*(B+1) by omega)) x hx)

end BinaryNear

theorem weighted_bipartite_matching_binary_isolation :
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
  obtain ⟨C,hC,h⟩ := BinaryNear.for_plan t
  exact ⟨C,hC,_,BinaryNear.binaryProgram t,h ε hp⟩

end WM

/-!
## Stronger, run-sensitive lengths and rational output

The rest of this file gives a sharper version for k ≥ 3. We retain the
actual time in the bound on the proof clock until the last step. We also
exhibit the two answers over ℚ and a *single* list of reduced rationals
representing the whole trace for every initial memory.
-/
namespace WM.BinaryNear
open Machine Bits
noncomputable section

def liftAnswers (a : Answers ℚ) : Answers ℝ :=
  (a.1.map (List.map embedEdge),a.2.map embedEdge)

private theorem upMatch {H : Instance ℚ} {P : Edges ℚ}
    (h : Matching H.edges P) : Matching (embed H).edges (P.map embedEdge) := by
  refine ⟨List.map_subset _ h.sub,?_,?_⟩
  · rw [List.map_map]; exact h.left
  · rw [List.map_map]; exact h.right

private theorem upPerfect {H : Instance ℚ} {P : Edges ℚ}
    (h : Perfect H P) : Perfect (embed H) (P.map embedEdge) := by
  refine ⟨upMatch h.toMatching,?_,?_⟩
  · rw [List.map_map]; exact h.coverL
  · rw [List.map_map]; exact h.coverR

private theorem pullList {E : Edges ℚ} {M : Edges ℝ} (h : M ⊆ E.map embedEdge) :
    ∃ P : Edges ℚ, P ⊆ E ∧ P.map embedEdge = M := by
  induction M with
  | nil => exact ⟨[],List.nil_subset _,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.cons_subset.mp h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp a
    obtain ⟨P,hP,rfl⟩ := ih b
    exact ⟨e::P,List.cons_subset.mpr ⟨he,hP⟩,rfl⟩

private theorem downMatch {H : Instance ℚ} {M : Edges ℝ}
    (h : Matching (embed H).edges M) :
    ∃ P : Edges ℚ, Matching H.edges P ∧ P.map embedEdge = M := by
  obtain ⟨P,hP,rfl⟩ := pullList h.sub
  obtain ⟨_,hl,hr⟩ := h
  rw [List.map_map] at hl hr
  exact ⟨P,⟨hP,hl,hr⟩,rfl⟩

private theorem downPerfect {H : Instance ℚ} {M : Edges ℝ}
    (h : Perfect (embed H) M) :
    ∃ P : Edges ℚ, Perfect H P ∧ P.map embedEdge = M := by
  obtain ⟨P,hP,rfl⟩ := downMatch h.toMatching
  obtain ⟨_,hl,hr⟩ := h
  rw [List.map_map] at hl hr
  exact ⟨P,⟨hP,hl,hr⟩,rfl⟩

private theorem upTotal (P : Edges ℚ) :
    total wt (P.map embedEdge) = ((total wt P : ℚ) : ℝ) := by
  induction P with
  | nil => simp [total]
  | cons e t ih =>
    simp only [total,List.map_cons,List.sum_cons,Rat.cast_add] at ih ⊢
    rw [ih]; rfl

theorem rational_answers {H : Instance ℚ} {a : Answers ℝ} (h : CorrectAnswers (embed H) a) :
    ∃ b : Answers ℚ, liftAnswers b = a ∧ CorrectAnswers H b := by
  rcases a with ⟨A,B⟩
  change PerfectAnswer (embed H) A ∧ Best (embed H).edges wt B at h
  obtain ⟨⟨hn,ho⟩,hM,hB⟩ := h
  obtain ⟨Q,hQ,rfl⟩ := downMatch hM
  have hq : Best H.edges wt Q := by
    refine ⟨hQ,fun P hp => ?_⟩
    have hx := hB _ (upMatch hp)
    rw [upTotal,upTotal] at hx
    exact_mod_cast hx
  cases A with
  | none =>
    have hno : ¬∃ P, Perfect H P := fun ⟨_,hp⟩ => hn.mp rfl ⟨_,upPerfect hp⟩
    exact ⟨(none,Q),rfl,⟨iff_of_true rfl hno,fun _ h => by cases h⟩,hq⟩
  | some M =>
    obtain ⟨hA,ha⟩ := ho _ rfl
    obtain ⟨P,hP,rfl⟩ := downPerfect hA
    refine ⟨(some P,Q),rfl,⟨?_,?_⟩,hq⟩
    · constructor
      · intro bad
        cases bad
      · exact fun hh => (hh ⟨_,hP⟩).elim
    · intro T he
      have ht : P = T := Option.some.inj he
      subst T
      refine ⟨hP,fun T ht => ?_⟩
      have hx := ha _ (upPerfect ht)
      rw [upTotal,upTotal] at hx
      exact_mod_cast hx

def bitLength (q : ℚ) := 1 + digits q.num.natAbs + digits q.den

private theorem list_lift {L : List ℝ} {K : ℕ}
    (h : ∀ x ∈ L, ∃ q : ℚ, (q:ℝ)=x ∧ bitLength q ≤ K) :
    ∃ Z : List ℚ, Z.map (fun q : ℚ => (q:ℝ)) = L ∧ (∀ q ∈ Z, bitLength q ≤ K) ∧
      (Z.map bitLength).sum ≤ Z.length*K := by
  induction L with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons x L ih =>
    obtain ⟨q,rfl,hq⟩ := h x List.mem_cons_self
    obtain ⟨Z,rfl,hZ,hs⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨q::Z,rfl,?_,?_⟩
    · exact List.forall_mem_cons.mpr ⟨hq,hZ⟩
    · simp only [List.map_cons,List.length_cons,List.sum_cons,Nat.succ_mul]
      omega

/-- The clock can be stopped at B+T. This is an estimate on a single
actual execution, with no parameter from the asymptotics. -/
private theorem measured {B T : ℕ} {L : List ℝ} {v : Window}
    (hx : v.t ≤ B+T) (hL : L.length ≤ 3*T)
    (hv : ∀ x ∈ L, Fits v cap x) :
    let X := max (B + 1) T
    ∃ Z : List ℚ, Z.map (fun q : ℚ => (q:ℝ)) = L ∧ Z.length ≤ 3*T ∧
      (∀ q ∈ Z, bitLength q ≤ (4*4^9+3)*X^9) ∧
      (Z.map bitLength).sum ≤ (3*(4*4^9+3))*X^10 := by
  intro X
  have hB : B + 1 ≤ X := le_max_left _ _
  have hT : T ≤ X := le_max_right _ _
  have hX : 1 ≤ X := by omega
  have he : size v.t cap ≤ 4^9*X^9 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (show 2*(v.t+1) ≤ 4*X by omega) _
  have fit : ∀ x ∈ L, ∃ q : ℚ, (q:ℝ)=x ∧ bitLength q ≤ (4*4^9+3)*X^9 := by
    intro x hx'
    obtain ⟨q,hq,hb⟩ := Near.reduced_bits ((hv x hx').encoded
      (le_refl (2*size v.t cap)))
    have hd : 1 ≤ X^9 := Nat.one_le_pow _ _ hX
    refine ⟨q,hq,hb.trans ?_⟩
    rw [add_mul,mul_assoc]
    omega
  obtain ⟨Z,heq,hZ,hs⟩ := list_lift fit
  rw [← heq,List.length_map] at hL
  refine ⟨Z,heq,hL,hZ,hs.trans ?_⟩
  apply (Nat.mul_le_mul_right _ (hL.trans (Nat.mul_le_mul_left 3 hT))).trans
  apply le_of_eq
  ring

theorem trace_bits (t : Near.Plan) (H : Instance ℚ) :
    let p := binaryProgram t
    let T := (p.observe (embed H).input Near.blank).time
    let X := max (inputBits H + 1) T
    ∃ Z : List ℚ, (∀ s, p.trace (embed H).input s = Z.map (fun q : ℚ => (q:ℝ))) ∧
      Z.length ≤ 3*T ∧
      (∀ q ∈ Z, bitLength q ≤ (4*4^9+3)*X^9) ∧
      (Z.map bitLength).sum ≤ (3*(4*4^9+3))*X^10 := by
  obtain ⟨v,hv,_⟩ := certified t (Bits.initial H) (embed H).input Near.blank
    ⟨input_ok H,Near.blank_ok _⟩
  obtain ⟨Z,heq,hz⟩ := measured (B:=inputBits H) hv.bound
    (Cmd.trace_length (binaryProgram t) (embed H).input Near.blank) hv.seen
  exact ⟨Z,fun s => (traces t (embed H) s Near.blank).trans heq.symm,hz⟩

/-- An integral comparison, used for a = 9 and a = 10. -/
theorem lift_power {T A p m B a : ℕ} (ht : Near.Cost p A m T)
    (hp : 0 < p) (hm : m ≤ B) (ha : a ≤ p) :
    (max (B+1) T)^a ≤ (A+1)^a * (B+1)^(a+1) := by
  have hu : (max (B+1) T)^p ≤ (A+1)*(B+1)^(p+1) := by
    rcases le_total (B+1) T with h|h
    · rw [max_eq_right h]
      exact (ht.increase hm).enlarge (Nat.le_succ A)
    · rw [max_eq_left h]
      exact (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ p)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have he : (p+1)*a ≤ (a+1)*p := by nlinarith
  have hpow := Nat.pow_le_pow_left hu a
  rw [← pow_mul,mul_comm p a,pow_mul,mul_pow,← pow_mul (B+1)] at hpow
  by_contra! hn
  apply (Nat.pow_lt_pow_left hn hp.ne').not_ge
  rw [mul_pow,← pow_mul (B+1)]
  exact hpow.trans (Nat.mul_le_mul (Nat.le_self_pow hp.ne' _) (Nat.pow_le_pow_right
    (Nat.succ_pos _) he))

/-- One fixed program and constant for a whole range of exponents, including
a bound on the sum of all bit lengths with multiplicity. -/
theorem sharper_for_plan (t : Near.Plan) (hk : 3 ≤ t.k) :
    ∃ C : ℕ, 0 < C ∧ ∀ ε : ℝ, 1 ≤ ((4*t.k:ℕ):ℝ)*ε →
      ∀ G : Instance ℝ, ∃! r : Run (Answers ℝ),
        (∀ s, (binaryProgram t).observe G.input s = r) ∧
        CorrectAnswers G r.val ∧
        (r.time : ℝ) ≤ (C : ℝ) * (1 + (G.m : ℝ)^(1+ε)) ∧
        (∀ s u, (binaryProgram t).trace G.input s = (binaryProgram t).trace G.input u) ∧
        (∀ s, ((binaryProgram t).trace G.input s).length ≤ 3*r.time) ∧
        (∀ H : Instance ℚ, G = embed H →
          ∃ (b : Answers ℚ) (Z : List ℚ), liftAnswers b = r.val ∧ CorrectAnswers H b ∧
            (∀ s, (binaryProgram t).trace G.input s = Z.map (fun q : ℚ => (q:ℝ))) ∧
            Z.length ≤ 3*r.time ∧
            (∀ q ∈ Z, bitLength q ≤ C*(inputBits H+1)^10) ∧
            (Z.map bitLength).sum ≤ C*(inputBits H+1)^11) := by
  have h10 : 10 ≤ t.p := by unfold Near.Plan.p; omega
  obtain ⟨A,h⟩ := program_spec t
  let F : ℕ := 4*4^9+3
  let C := 4*(A+1) + F*(A+1)^9 + (3*F)*(A+1)^10
  have h₁ : 4*(A+1) ≤ C := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have h₂ : F*(A+1)^9 ≤ C := le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have h₃ : 3*F*(A+1)^10 ≤ C := Nat.le_add_left _ _
  refine ⟨C,lt_of_lt_of_le (by positivity) h₁,fun ε hp G => ?_⟩
  obtain ⟨he,hc,ht⟩ := h G Near.blank
  refine ⟨(binaryProgram t).observe G.input Near.blank,
    ⟨he,hc,?_,traces t G,?_,?_⟩,fun _ hy => (hy.1 Near.blank).symm⟩
  · apply ((ht.enlarge (Nat.le_succ A)).real t.ppos hp).trans
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) (by positivity)
  · intro s
    rw [← he s]
    exact Cmd.trace_length (binaryProgram t) _ _
  · rintro H rfl
    obtain ⟨b,hb,hb'⟩ := rational_answers hc
    obtain ⟨Z,hZ,hl,hp',hs⟩ := trace_bits t H
    refine ⟨b,Z,hb,hb',hZ,hl,fun q hq => (hp' q hq).trans ?_,hs.trans ?_⟩
    · apply (Nat.mul_le_mul_left F (lift_power ht t.ppos (edgeCount H)
        (show 9 ≤ t.p by omega))).trans
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ h₂
    · apply (Nat.mul_le_mul_left (3*F) (lift_power ht t.ppos (edgeCount H) h10)).trans
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ h₃

end
end WM.BinaryNear

namespace WM
open Machine BinaryNear
open Bits (embed inputBits)

/-- The strengthened integrated theorem. The program is the fixed, explicit
binary-isolation program. Rational inputs admit exact rational answers and
one rational scalar trace whose total encoded length is bounded as well. -/
theorem weighted_bipartite_matching_strong :
    ∀ ε : ℝ, 0 < ε → ∃ (t : Near.Plan) (C : ℕ), 3 ≤ t.k ∧ 0 < C ∧
      ∀ G : Instance ℝ, ∃! r : Run (Answers ℝ),
        (∀ s, (binaryProgram t).observe G.input s = r) ∧
        (r.val.1 = none ↔ ¬ ∃ M, Perfect G M) ∧
        (∀ M, r.val.1 = some M → Perfect G M ∧
          ∀ P, Perfect G P → total wt M ≤ total wt P) ∧
        Matching G.edges r.val.2 ∧
        (∀ P, Matching G.edges P → total wt P ≤ total wt r.val.2) ∧
        (r.time : ℝ) ≤ (C : ℝ) * (1 + (G.m : ℝ)^(1+ε)) ∧
        (∀ s u, (binaryProgram t).trace G.input s = (binaryProgram t).trace G.input u) ∧
        (∀ s, ((binaryProgram t).trace G.input s).length ≤ 3*r.time) ∧
        (∀ H : Instance ℚ, G = embed H →
          ∃ (b : Answers ℚ) (Z : List ℚ), liftAnswers b = r.val ∧ CorrectAnswers H b ∧
            (∀ s, (binaryProgram t).trace G.input s = Z.map (fun q : ℚ => (q:ℝ))) ∧
            Z.length ≤ 3*r.time ∧
            (∀ q ∈ Z, 1 + Bits.digits q.num.natAbs + Bits.digits q.den ≤ C*(inputBits H+1)^10) ∧
            (Z.map bitLength).sum ≤ C*(inputBits H+1)^11) := by
  intro ε hε
  obtain ⟨k,hk,hp⟩ := Near.Cost.choose hε
  let t : Near.Plan := ⟨max 3 k,by omega⟩
  have ht : 3 ≤ t.k := le_max_left _ _
  have he : 1 ≤ ((4*t.k:ℕ):ℝ)*ε := hp.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.mul_le_mul_left 4 (le_max_right _ _))) hε.le)
  obtain ⟨C,hC,h⟩ := sharper_for_plan t ht
  refine ⟨t,C,ht,hC,fun G => ?_⟩
  obtain ⟨r,⟨hr,⟨⟨hn,ho⟩,ha,hb⟩,hz⟩,_⟩ := h ε he G
  exact ⟨r,⟨hr,hn,ho,ha,hb,hz⟩,fun _ hy => (hy.1 Near.blank).symm.trans (hr Near.blank)⟩

end WM
