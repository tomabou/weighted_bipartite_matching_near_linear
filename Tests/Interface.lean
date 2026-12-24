import BinaryNear

/-!
Read the theorem through an edge-list interface independent of the project's
predicates for valid instances, answers, costs, time, and bit lengths.
Only the pseudocode language, its arithmetic trace, and the shape of its
three scratch buffers are shared with the algorithm. This is a consumer
of the integrated theorem and does not enter its proof.
-/
namespace Interface
open WM.Machine

abbrev Records (W : Type) := List (ℕ × ℕ × ℕ × W)
abbrev In := (ℕ × ℕ) × Records ℝ
abbrev Out := Option (Records ℝ) × Records ℝ
abbrev Store := WM.Near.Memory

def admissible (E M : Records ℝ) : Prop :=
  (∀ e ∈ M, e ∈ E) ∧
  (M.map (fun e => e.2.1)).Nodup ∧ (M.map (fun e => e.2.2.1)).Nodup

def full (l r : ℕ) (E M : Records ℝ) : Prop :=
  admissible E M ∧ M.length = l ∧ M.length = r

noncomputable def value (M : Records ℝ) : ℝ := (M.map (fun e => e.2.2.2)).sum
noncomputable def realRecords (E : Records ℚ) : Records ℝ :=
  E.map (fun e => (e.1,e.2.1,e.2.2.1,(e.2.2.2:ℝ)))

def width (n : ℕ) := n.log2+1
def widthQ (x : ℚ) := 1 + width x.num.natAbs + width x.den
def lengthIn (l r : ℕ) (E : Records ℚ) :=
  width l + width r + (E.map (fun e => width e.1 + width e.2.1 + width e.2.2.1 +
    widthQ e.2.2.2)).sum

private theorem width_agrees (H : WM.Instance ℚ) :
    WM.Bits.inputBits H = lengthIn H.l H.r H.edges := by
  suffices h : ∀ E : Records ℚ, E.length + (E.map WM.Bits.recordBits).sum =
      (E.map (fun e => width e.1 + width e.2.1 + width e.2.2.1 + widthQ e.2.2.2)).sum by
    unfold lengthIn WM.Bits.inputBits WM.Instance.m
    rw [add_assoc _ H.edges.length,h]
    rfl
  intro E
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    rw [← ih]
    unfold WM.Bits.recordBits WM.number WM.src WM.dst WM.wt widthQ
    simp only [width,WM.Bits.digits]
    omega

private theorem valid_iff (E P : Records ℝ) : admissible E P ↔ WM.Matching E P :=
  ⟨fun h => ⟨fun {e} he => h.1 e he,h.2.1,h.2.2⟩,
   fun h => ⟨fun _ he => h.sub he,h.left,h.right⟩⟩

private theorem full_iff (G : WM.Instance ℝ) (P : Records ℝ) :
    full G.l G.r G.edges P ↔ WM.Perfect G P := by
  constructor
  · intro h
    exact ((valid_iff _ _).mp h.1).perfect_iff.mpr h.2
  · intro h
    exact ⟨(valid_iff _ _).mpr h.toMatching,h.toMatching.perfect_iff.mp h⟩

private theorem actual {f : Effect Store In Out} (p : Cmd ℝ f) (x : In)
    (s : Store) (R : Run Out) (h : p.observe x s = R) :
    (p.run x s).val.1 = (R.val.1,R.val.2) ∧ (p.run x s).time = R.time := by
  subst R
  exact ⟨rfl,rfl⟩

theorem edge_list :
    ∀ ε : ℝ, 0 < ε → ∃ (C : ℕ) (f : Effect Store In Out) (p : Cmd ℝ f), 0 < C ∧
      ∀ (l r : ℕ) (E : Records ℝ),
        (E.map (fun e => e.1)).Nodup →
        (∀ e ∈ E, e.2.1 < l ∧ e.2.2.1 < r) →
        ∃ (A : Option (Records ℝ)) (D : Records ℝ) (T : ℕ),
          (∀ s, (p.run ((l,r),E) s).val.1 = (A,D) ∧ (p.run ((l,r),E) s).time = T) ∧
          (A = none ↔ ¬∃ P, full l r E P) ∧
          (∀ M, A = some M → full l r E M ∧ ∀ P, full l r E P → value M ≤ value P) ∧
          admissible E D ∧ (∀ P, admissible E P → value P ≤ value D) ∧
          (T:ℝ) ≤ (C:ℝ)*(1+(E.length:ℝ)^(1+ε)) ∧
          (∀ s u, p.trace ((l,r),E) s = p.trace ((l,r),E) u) ∧
          (∀ F : Records ℚ, E = realRecords F →
            ∃ Z : List ℚ, (∀ s, p.trace ((l,r),E) s = Z.map (fun q : ℚ => (q:ℝ))) ∧
              Z.length ≤ 3*T ∧ (∀ q ∈ Z, widthQ q ≤ C*(lengthIn l r F+1)^10) ∧
              (Z.map widthQ).sum ≤ C*(lengthIn l r F+1)^11) := by
  intro ε hp
  obtain ⟨t,C,_,hc,h⟩ := WM.weighted_bipartite_matching_strong ε hp
  refine ⟨C,_,WM.BinaryNear.binaryProgram t,hc,fun l r E hd hb => ?_⟩
  let G : WM.Instance ℝ := ⟨l,r,E,hd,hb⟩
  obtain ⟨R,⟨he,hn,ho,hv,hm,ht,hts,_,hr⟩,_⟩ := h G
  refine ⟨R.val.1,R.val.2,R.time,?_,?_,?_,(valid_iff _ _).mpr hv,
    fun P hP => hm P ((valid_iff _ _).mp hP),ht,hts,?_⟩
  · intro s
    exact actual (WM.BinaryNear.binaryProgram t) ((l,r),E) s R (he s)
  · apply hn.trans
    exact not_congr (exists_congr (fun P => (full_iff G P).symm))
  · intro M hM
    obtain ⟨hm',hp'⟩ := ho M hM
    exact ⟨(full_iff G M).mpr hm', fun P hP => hp' P ((full_iff G P).mp hP)⟩
  · intro F ha
    have hf : (F.map WM.number).Nodup := by
      rw [ha,realRecords,List.map_map] at hd
      exact hd
    have hb' : ∀ e ∈ F, WM.src e < l ∧ WM.dst e < r := by
      intro e he'
      rw [ha] at hb
      exact hb (WM.Bits.embedEdge e) (List.mem_map_of_mem (f:=WM.Bits.embedEdge) he')
    let H : WM.Instance ℚ := ⟨l,r,F,hf,hb'⟩
    have heq : G = WM.Bits.embed H := by
      cases ha
      rfl
    obtain ⟨_,Z,_,_,hz,hl,hb₁,hb₂⟩ := hr H heq
    rw [width_agrees] at hb₁ hb₂
    exact ⟨Z,hz,hl,hb₁,hb₂⟩

end Interface

#print axioms Interface.edge_list

/-!
This additional consequence counts the records in the two returned lists.
An unsigned field of width d has d-1 ones followed by a zero and its d digits.
For each edge there is also a sign and a list-cons bit. Each list ends in a
zero and the optional list has a presence bit. We count this representation
of the answer, without adding serialization to the program being analyzed.
-/
namespace Interface
open WM WM.Bits WM.BinaryNear

def recordsBits (M : Records ℚ) := M.length + (M.map recordBits).sum

def listBits (M : Records ℚ) := 2 * recordsBits M + 1

def outputBits (a : Answers ℚ) :=
  1 + a.1.elim 0 listBits + listBits a.2

theorem used_once {H : Instance ℚ} {M : Records ℚ} (h : Matching H.edges M) :
    recordsBits M + 2 ≤ inputBits H := by
  have hsum : (M.map recordBits).sum ≤ (H.edges.map recordBits).sum := by
    rw [← List.sum_toFinset _ h.nodup, ← List.sum_toFinset _ H.nodup]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ he => List.mem_toFinset.mpr (h.sub (List.mem_toFinset.mp he)))
      (fun _ _ _ => Nat.zero_le _)
  have hl := h.length_le_edges
  unfold recordsBits inputBits Instance.m digits
  omega

theorem answer_bits {H : Instance ℚ} {a : Answers ℚ} (h : CorrectAnswers H a) :
    outputBits a ≤ 4 * inputBits H := by
  have hD := used_once (H:=H) h.2.1
  unfold outputBits
  cases hA : a.1 with
  | none => simp only [Option.elim, listBits]; omega
  | some M =>
    have hM := used_once (H:=H) (h.1.2 _ hA).1.toMatching
    simp only [Option.elim, listBits]
    omega

/-- The rational case directly on the evaluation of the same program.
The bit count for the answer includes the record numbers and both endpoints.
The trace sum counts repeated occurrences, including index operations. -/
theorem rational_run :
    ∀ ε : ℝ, 0 < ε → ∃ (t : Near.Plan) (C : ℕ), 3 ≤ t.k ∧ 0 < C ∧
      ∀ H : Instance ℚ, ∃ (b : Answers ℚ) (T : ℕ) (Z : List ℚ),
        (∀ s, (binaryProgram t).observe (embed H).input s = ⟨liftAnswers b,T⟩ ∧
          (binaryProgram t).trace (embed H).input s = Z.map (fun q : ℚ => (q:ℝ))) ∧
        (b.1 = none ↔ ¬ ∃ P, Perfect H P) ∧
        (∀ M, b.1 = some M → Perfect H M ∧
          ∀ P, Perfect H P → total wt M ≤ total wt P) ∧
        Matching H.edges b.2 ∧ (∀ P, Matching H.edges P → total wt P ≤ total wt b.2) ∧
        (T : ℝ) ≤ (C : ℝ) * (1 + (H.m : ℝ)^(1+ε)) ∧
        outputBits b ≤ 4 * inputBits H ∧ Z.length ≤ 3*T ∧
        (∀ q ∈ Z, widthQ q ≤ C*(inputBits H+1)^10) ∧
        (Z.map widthQ).sum ≤ C*(inputBits H+1)^11 := by
  intro ε hε
  obtain ⟨t,C,hk,hC,h⟩ := weighted_bipartite_matching_strong ε hε
  refine ⟨t,C,hk,hC,fun H => ?_⟩
  obtain ⟨r,⟨hr,_,_,_,_,ht,_,_,hq⟩,_⟩ := h (embed H)
  obtain ⟨b,Z,he,hb,hZ,hlen,hq',hs⟩ := hq H rfl
  have hm : (embed H).m = H.m := List.length_map embedEdge
  rw [hm] at ht
  refine ⟨b,r.time,Z,?_,hb.1.1,hb.1.2,hb.2.1,hb.2.2,ht,
    answer_bits hb,hlen,hq',hs⟩
  intro s
  exact ⟨(hr s).trans (congrArg (fun v => Machine.Run.mk v r.time) he.symm),hZ s⟩

end Interface

#print axioms Interface.rational_run
