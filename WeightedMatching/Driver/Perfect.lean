import WeightedMatching.Driver.Spec

/-! Composition of parallel-edge reduction, feasibility, weighted
deletion, and the unweighted search on the surviving original records. -/
namespace WM.Driver
open Machine Machine.Code

abbrev Aux (σ : Type) (W : Type := ℝ) := σ × HK.RAM W
abbrev Space (σ : Type) (W : Type := ℝ) := Parallel.Buckets W × Aux σ W

section
variable {σ W : Type} [LinearOrder W]
variable (f : Effect σ (Input W × Edges W) (Edges W))

def recover (x : Input W × Edges W) (s : Aux σ W) :=
  let r := f x s.1
  let t := HK.solve (x.1.1,r.1) s.2
  (t.1,r.2,t.2)

def choose (i : Input W) (o : Option (Edges W)) (s : Aux σ W) :=
  o.elim (none,s) (fun M => recover f (i,M) s)

def simple (i : Input W) (s : Aux σ W) :=
  let r := HK.solve i s.2
  choose f i r.1 (s.1,r.2)

def perfect (i : Input W) (s : Space σ W) :=
  let r := Parallel.collapse i s.1
  let t := simple f (i.1,r.1) s.2
  (t.1,r.2,t.2)

def overhead (b : Bound) : Bound := fun n m => b n m + 121000 * rate n m

theorem overhead_mono {b : Bound} (h : Increasing b) : Increasing (overhead b) :=
  fun _ _ _ _ hn hm => Nat.add_le_add (h _ _ _ _ hn hm)
    (Nat.mul_le_mul_left _ (rate_mono _ _ _ _ hn hm))

variable {f} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W]

namespace P

def recover (p : Cmd W f) : Cmd W (Driver.recover f) :=
  p.left.bind (Cmd.onInput (arg.fst.fst.fst.pair arg.snd) HK.P.solve.right)

def choose (p : Cmd W f) : Cmd W (fun (x : Input W × Option (Edges W)) =>
    Driver.choose f x.1 x.2) :=
  .caseOpt arg.snd (.pure (atom .none)) (Cmd.onInput (arg.fst.fst.pair arg.snd) (recover p))

def simple (p : Cmd W f) : Cmd W (Driver.simple f) := HK.P.solve.right.bind (choose p)

def perfect (p : Cmd W f) : Cmd W (Driver.perfect f) :=
  Parallel.P.collapse.left.bind (Cmd.onInput (arg.fst.fst.pair arg.snd) (simple p).right)

end P
end

noncomputable section
variable {σ : Type} {f : RedFn σ}

variable {p : Cmd ℝ f} {b : Bound} {G : Instance ℝ}

theorem survivor_answer {E : Edges ℝ} {M : Edges ℝ} (hm : Perfect G M)
    (h : Reduced G E) {o : Option (Edges ℝ)} (ho : Feasible (G.restrict h.sub) o) :
    PerfectAnswer G o := by
  cases o with
  | none =>
    obtain ⟨_,⟨X,hx⟩,_⟩ := Scale.common_price ⟨M,hm⟩
    exact (show ¬ ∃ N, Perfect (G.restrict h.sub) N from ho).elim (by
      exact ⟨X,h.witness hx⟩)
  | some N =>
    have hc := h.cheapest (M := N) ho
    exact ⟨⟨by simp,fun hn => (hn ⟨M,hm⟩).elim⟩,fun _ he => Option.some.inj he ▸ hc⟩

theorem recover_spec (hr : Reduces p b) (hs : Simple G) {M : Edges ℝ} (hm : Perfect G M)
    (s : Aux σ) :
    PerfectAnswer G (recover f (G.input,M) s).1 ∧
      (P.recover p).time (G.input,M) s ≤ b G.n G.m + 60000*rate G.n G.m+30 := by
  obtain ⟨h,hc⟩ := hr G M hs hm s.1
  obtain ⟨ho,ht⟩ := HK.P.solve_spec (G.restrict h.sub) s.2
  refine ⟨survivor_answer hm h ho,?_⟩
  have hT := ht.trans (Nat.mul_le_mul_left _ (restricted_rate h.sub))
  change HK.P.solve.time (G.input.1,(f (G.input,M) s.1).1) s.2 ≤ _ at hT
  unfold P.recover Cmd.onInput
  ram_time
  omega

theorem choose_spec (hr : Reduces p b) (hs : Simple G) {o : Option (Edges ℝ)}
    (ho : Feasible G o) (s : Aux σ) :
    PerfectAnswer G (choose f G.input o s).1 ∧
      (P.choose p).time (G.input,o) s ≤ b G.n G.m + 60000*rate G.n G.m+52 := by
  unfold P.choose Cmd.onInput
  rw [Cmd.time_caseOpt]
  cases o with
  | none =>
    refine ⟨⟨⟨fun _ => ho,fun _ => rfl⟩,by simp [choose]⟩,?_⟩
    simp [Option.elim,arg,snd]
  | some M =>
    obtain ⟨hp,ht⟩ := recover_spec hr hs (M := M) ho s
    refine ⟨hp,?_⟩
    simp only [Option.elim,Cmd.time_pure,Cmd.time_seq,arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps,time_pair]
    omega

theorem simple_spec (hr : Reduces p b) (hs : Simple G) (s : Aux σ) :
    PerfectAnswer G (simple f G.input s).1 ∧
      (P.simple p).time G.input s ≤ b G.n G.m + 120000*rate G.n G.m+61 := by
  obtain ⟨ho,ht⟩ := HK.P.solve_spec G s.2
  obtain ⟨hp,hc⟩ := choose_spec hr hs ho (s.1,(HK.solve G.input s.2).2)
  refine ⟨hp,?_⟩
  change HK.P.solve.time G.input s.2 ≤ 60000*rate G.n G.m at ht
  unfold P.simple
  ram_time
  omega

theorem perfect_spec (hr : Reduces p b) (hb : Increasing b) :
    SolvesPerfect (P.perfect p) (overhead b) := by
  intro G s
  let t := Parallel.winners G.r G.edges s.1
  let D := Parallel.graph G t
  have h : Parallel.Minimal G t := Parallel.winners_minimal G s.1
  obtain ⟨ho,ht⟩ := simple_spec hr h.simple s.2
  refine ⟨h.answer ho,?_⟩
  have hu := Parallel.P.collapse_time G.input s.1
  change Parallel.P.collapse.time G.input s.1 ≤ 403*G.m+54 at hu
  have hm : D.m ≤ G.m := List.Sublist.length_le List.filter_sublist
  have hc : b D.n D.m ≤ b G.n G.m := hb _ _ _ _ le_rfl hm
  have hz : rate D.n D.m ≤ rate G.n G.m := rate_mono _ _ _ _ le_rfl hm
  have ht' : (P.simple p).time (G.input.1,(Parallel.collapse G.input s.1).1) s.2 ≤
      b G.n G.m + 120000*rate G.n G.m+61 :=
    ht.trans (Nat.add_le_add_right (Nat.add_le_add hc (Nat.mul_le_mul_left _ hz)) _)
  unfold P.perfect Cmd.onInput overhead
  ram_time
  have := one_rate G.n G.m
  have := m_rate G
  omega

end
end WM.Driver
