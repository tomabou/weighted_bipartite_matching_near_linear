import WeightedMatching.Fast.Uniform
import WeightedMatching.Independence.Driver

/-!
# 重み付き二部マッチングの主定理

入力は左右の頂点数と番号付き辺リスト。重みは任意の実数。
`program` は入力に依存しない一つの有限なプログラムである。
`run` は結果、作業領域の最終状態、基本操作数を同時に返す。
-/
namespace WM
open Machine

abbrev Work := Driver.Memory (Driver.Space Unit)

/-- The parameter is fixed once, before seeing the input. -/
noncomputable def program := Driver.P.both (Driver.P.perfect (Fast.P.reducer 96))

theorem program_spec : ∃ C : ℕ, 0 < C ∧ Solves program (fun n m => C*rate n m) := by
  obtain ⟨B,hB⟩ := Fast.fast (J:=96) (by decide)
  exact ⟨17*(4*B+121000)+3000,by omega,Driver.fast_spec hB⟩

theorem scratch_independent (G : Instance ℝ) (s t : Work) :
    program.observe G.input s = program.observe G.input t := by
  obtain ⟨B,hB⟩ := Fast.fast (J:=96) (by decide)
  have hi : Increasing (fun n m => 4*B*rate n m) :=
    fun _ _ _ _ hn hm => Nat.mul_le_mul_left _ (rate_mono _ _ _ _ hn hm)
  obtain ⟨he,ht⟩ := Driver.both_eq hB.reduces hi G s t
  simp only [Cmd.observe,Cmd.value]
  change program.time G.input s=program.time G.input t at ht
  exact congrArg₂ Run.mk he ht

theorem rate_le (n m : ℕ) : rate n m ≤ 1 + m * Nat.sqrt n :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_sqrt.mpr
    ((Nat.sqrt_le _).trans (min_le_left _ _)))) _

theorem rate_le_edges (n m : ℕ) : rate n m ≤ 1 + 2*m^2 := by
  have h := (Nat.sqrt_le_self (min n (2*m))).trans (min_le_right _ _)
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left m h).trans_eq (by ring)) _

theorem Solves.observe {C : ℕ} {f : FullFn Work} {p : Cmd ℝ f}
    (h : Solves p (fun n m => C*rate n m))
    (hd : ∀ (G : Instance ℝ) (s t : Work), p.observe G.input s = p.observe G.input t)
    (G : Instance ℝ) :
    ∃! r : Run (Answers ℝ), (∀ s : Work, p.observe G.input s = r) ∧
      (r.val.1 = none ↔ ¬ ∃ M, Perfect G M) ∧
      (∀ M, r.val.1 = some M → Cheapest G M) ∧
      Matching G.edges r.val.2 ∧
      (∀ P, Matching G.edges P → total wt P ≤ total wt r.val.2) ∧
      r.time ≤ C * (1 + G.m * Nat.sqrt G.n) := by
  obtain ⟨r,⟨he,⟨⟨hn,hp⟩,hm,hb⟩,ht⟩,_⟩ := h G default
  subst r
  exact ⟨p.observe G.input default,
    ⟨fun s => hd G s default,hn,hp,hm,hb,ht.trans (Nat.mul_le_mul_left _ (rate_le _ _))⟩,fun _ hy => (hy.1 default).symm⟩

/-- 入力だけで答えと時間が一意に決まる。作業領域の初期内容は任意。
完全解の有無、最小費用完全解、サイズ自由の最大重み解、
一様な演算数上界を一つの実行について述べる。整数平方根は切り捨て。 -/
theorem weighted_bipartite_matching :
    ∃ C : ℕ, 0 < C ∧ ∃ (f : FullFn Work) (p : Cmd ℝ f),
      ∀ G : Instance ℝ, ∃! r : Run (Answers ℝ),
        (∀ s : Work, p.observe G.input s = r) ∧
        (r.val.1 = none ↔ ¬ ∃ M, Perfect G M) ∧
        (∀ M, r.val.1 = some M → Perfect G M ∧
          ∀ P, Perfect G P → total wt M ≤ total wt P) ∧
        Matching G.edges r.val.2 ∧
        (∀ P, Matching G.edges P → total wt P ≤ total wt r.val.2) ∧
        r.time ≤ C * (1 + G.m * Nat.sqrt G.n) := by
  obtain ⟨C,hC,h⟩ := program_spec
  exact ⟨C,hC,_,program,h.observe scratch_independent⟩

theorem to_real_bound {n m C T : ℕ} (ht : T ≤ C*rate n m) :
    (T:ℝ) ≤ C * (1 + m * Real.sqrt n) := by
  have hs : (n.sqrt : ℝ) ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [pow_two]
    exact_mod_cast Nat.sqrt_le _
  have hc : (T:ℝ) ≤ C * (1 + (m:ℝ)*n.sqrt) := by
    exact_mod_cast ht.trans (Nat.mul_le_mul_left _ (rate_le _ _))
  exact hc.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m)) 1) (Nat.cast_nonneg C))

/-- The bound with the ordinary real square root follows with the same constant. -/
theorem real_bound :
    ∃ C : ℕ, 0<C ∧ ∀ (G : Instance ℝ) (s : Work),
      ((program.observe G.input s).time : ℝ) ≤ C * (1 + G.m * Real.sqrt G.n) := by
  obtain ⟨C,hC,h⟩ := program_spec
  refine ⟨C,hC,fun G s => ?_⟩
  obtain ⟨r,⟨he,_,ht⟩,_⟩ := h G s
  subst r
  exact to_real_bound ht

end WM
