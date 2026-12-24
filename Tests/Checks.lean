import WeightedMatching
import Mathlib.Data.Rat.Defs

/-!
Test-only specialization. On the stated range the first necessary
inequality in the gate fails. We keep the level calculation, the whole
executed path through the gate and the outer conditional, and omit the
unreachable code. The agreement theorem below compares the entire runs
over ℝ, including the final store and the operation count.
-/
namespace Checks
open WM Machine Machine.Code

section
variable {W : Type} [Field W] [LinearOrder W]

def level (i : Input W × Edges W) := (Direct.params W (i.1.2.length+(i.1.1.1+i.1.1.2))).1
def guard (L : ℕ) := if decide (5*(96*16) ≤ L) then true else false
/-- The first arm is unreachable in the tested range. -/
def reduced (i : Input W × Edges W) :=
  if guard (level i) then i.1.2 else Tight.reduce i.1

def measure : Code W (fun i : Input W × Edges W => level i) :=
  ((arg.fst.snd.len.binary (arg.fst.fst.fst.binary arg.fst.fst.snd .plusI) .plusI).seq
    Direct.P.params).fst
def check : Code W guard :=
  .branch (((nat 5).binary ((nat 96).binary (nat 16) .mulI) .mulI).binary arg .leI)
    (atom (.flag true)) (atom (.flag false))
def smallReducer : Code W (fun i : Input W × Edges W => reduced i) :=
  measure.extend (branch (arg.snd.seq check) arg.fst.fst.snd (arg.fst.fst.seq Tight.P.reduce))
def smallPerfect := Driver.P.perfect (σ := Unit) (.pure (smallReducer (W:=W)))
def small := Driver.P.both (smallPerfect (W:=W))
end

noncomputable section
set_option exponentiation.threshold 8000
set_option maxRecDepth 10000
set_option maxHeartbeats 350000
open WM.Driver
abbrev original := Driver.P.perfect (Fast.P.reducer 96)

theorem short {G : Instance ℝ} {M : Edges ℝ} (hp : Perfect G M) (hm : G.m ≤ 2^7600) :
    let i := (G.input,M)
    ¬ 5*Chain.depth 96 ≤ Fast.level i := by
  intro i
  have hh : G.m+1 ≤ 2^7601 := by
    have hu : 0<(2:ℕ)^7600 := by positivity
    rw [pow_succ]; omega
  have hl : Fast.level i < 7680 := by
    by_contra! h
    have ha : (2:ℕ)^7680 ≤ 196608 * (G.m+1) :=
      (Nat.pow_le_pow_right (by decide) h).trans (Fast.parameters hp).2
    have hb : 196608 * (G.m+1) ≤ (2:ℕ)^(18+7601) := by
      rw [pow_add]; exact Nat.mul_le_mul (by decide) hh
    exact (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (by decide : 18+7601<7680)).not_ge
      (ha.trans hb)
  change ¬7680≤_
  omega

theorem red_equal {G : Instance ℝ} {M : Edges ℝ} (hp : Perfect G M) (hm : G.m ≤ 2^7600) :
    let i := (G.input,M)
    reduced i = Fast.reduce 96 i ∧ smallReducer.time i = (Fast.P.reduce 96).time i := by
  intro i
  have hc : ¬ 5*Chain.depth 96 ≤ Fast.level i := short hp hm
  have hg : Gate.test 96 (Fast.level i)=false := by
    simp only [Gate.test,Gate.assess,Gate.select,decide_eq_false hc,Bool.false_and]
  have hd : guard (level i)=false := by
    show (if decide (5*Chain.depth 96≤Fast.level i) then true else false) = false
    rw [decide_eq_false hc]; rfl
  have ht : (check (W:=ℝ)).time (level i) = (Gate.P.test 96).time (Fast.level i) := by
    unfold check Gate.P.test
    rw [time_castFun,time_branch,time_branch]
    have hn : ¬ 5*(96*16) ≤ level i := hc
    rw [decide_eq_false hc,decide_eq_false hn,if_neg (by decide : ¬false=true),if_neg (by decide : ¬false=true)]
    rfl
  constructor
  · simp only [reduced,Fast.reduce,hd,hg,Bool.false_eq_true,if_false]
  · simp only [smallReducer,Fast.P.reduce,extend,time_seq,time_pair,time_branch,
      hg,hd,Bool.false_eq_true,if_false,ht]
    rfl

abbrev mini : RedFn Unit := fun i s => (reduced i,s)
abbrev ref : RedFn Unit := fun i s => (Fast.reduce 96 i,s)
abbrev sub : Cmd ℝ mini := .pure smallReducer

theorem choose_equal {G : Instance ℝ} {o : Option (Edges ℝ)} (s : Aux Unit)
    (ho : Feasible G o) (hm : G.m ≤ 2^7600) :
    choose mini G.input o s = choose ref G.input o s ∧
    (P.choose sub).time (G.input,o) s=(P.choose (Fast.P.reducer 96)).time (G.input,o) s := by
  simp only [choose,P.choose,Cmd.time_caseOpt]
  cases o with
  | none => simp only [Option.elim,Cmd.time_pure,and_self]
  | some M =>
    obtain ⟨he,ht⟩ := red_equal (G:=G) (M:=M) ho hm
    simp only [Option.elim,P.recover,Cmd.time_onInput,Cmd.time_bind,Cmd.time_left,
      recover,sub,Fast.P.reducer,Cmd.time_pure,mini,he,ht,and_self]

theorem perfect_equal (G : Instance ℝ) (s : Space Unit) (hm : G.m ≤ 2^7600) :
    perfect mini G.input s = perfect ref G.input s ∧
    smallPerfect.time G.input s = original.time G.input s := by
  let D := Parallel.graph G (Parallel.winners G.r G.edges s.1)
  have h : D.m ≤ G.m := List.Sublist.length_le List.filter_sublist
  obtain ⟨he,ht⟩ := choose_equal ((),(HK.solve D.input s.2.2).2)
    (HK.P.solve_spec D s.2.2).1 (h.trans hm)
  have inD : (G.input.1,(Parallel.collapse G.input s.1).1)=D.input := rfl
  change perfect mini G.input s = perfect ref G.input s ∧
    (P.perfect sub).time G.input s = original.time G.input s
  simp only [perfect,original,P.perfect,Cmd.time_bind,Cmd.time_onInput,
    Cmd.time_right,inD,simple,P.simple,he,ht,and_self]

/-- Equality of the complete executions, including the final working memory.
The mirror transformation can produce up to four times as many edges. -/
theorem agreement (G : Instance ℝ) (s : Work) (hm : 4*G.m ≤ 2^7600) :
    small.run G.input s = program.run G.input s := by
  obtain ⟨he,ht⟩ := perfect_equal G s.2.2 (by omega)
  have a := Mirror.layout_spec G s.1
  obtain ⟨he',ht'⟩ := perfect_equal a.graph (perfect ref G.input s.2.2).2
    (a.graph_size.trans hm)
  have hx : (Mirror.built G.input.2 s.1).1 = a.graph.input := rfl
  have hv : both (perfect mini) G.input s = both (perfect ref) G.input s := by
    simp only [both,free,he,hx,he']
  have hw : small.time G.input s = program.time G.input s := by
    change (P.both (g:=perfect mini) smallPerfect).time G.input s =
      (P.both (g:=perfect ref) original).time G.input s
    simp only [P.both,Cmd.time_right,Cmd.time_bind,free,
      P.free,Cmd.time_before,Cmd.time_left,Cmd.time_seq,he,hx,he',ht,ht']
  rw [← show Run.mk (small.run G.input s).val (small.time G.input s) = small.run G.input s from rfl,
      ← show Run.mk (program.run G.input s).val (program.time G.input s) = program.run G.input s from rfl]
  exact congrArg₂ Run.mk ((Cmd.value _ _ _).trans (hv.trans (Cmd.value _ _ _).symm)) hw

/-- The dynamic branch is selected for every sufficiently large
feasible reduced input, independently of its weights. -/
theorem large : ∃ N, ∀ (G : Instance ℝ) (M : Edges ℝ),
    Perfect G M → N ≤ G.m → Gate.test 96 (Fast.level (G.input,M)) = true := by
  obtain ⟨H,hH⟩ := Gate.eventual (by decide : 3≤96)
  refine ⟨2^H,fun G M hp hm => hH _ ?_⟩
  have ht := hm.trans ((Nat.le_add_right G.m _).trans (Fast.parameters hp).1)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp ht

/-- The large-input branch is nonvacuous. Diagonal graphs give
arbitrarily many edges on a simple feasible instance. -/
theorem unbounded (n : ℕ) :
    ∃ G : Instance ℝ, n ≤ G.m ∧ Simple G ∧ Perfect G G.edges ∧
      Gate.test 96 (Fast.level (G.input,G.edges)) = true := by
  obtain ⟨N,hN⟩ := large
  let k := max n N
  let record := fun i : ℕ => (i,i,i,(0:ℝ))
  let G : Instance ℝ := {
    l := k, r := k, edges := (List.range k).map record
    numbered := by simp [List.map_map,Function.comp_def,record,number,List.nodup_range]
    bounds := by
      intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      exact ⟨List.mem_range.mp hi,List.mem_range.mp hi⟩ }
  have hm : G.m=k := by simp [Instance.m,G]
  have hp : Perfect G G.edges := by
    refine ⟨⟨fun _ he => he,?_,?_⟩,?_,?_⟩ <;>
      simp [G,record,src,dst,List.map_map,Function.comp_def,List.nodup_range]
  have hs : Simple G := by
    change (((List.range k).map record).map (address k)).Nodup
    rw [List.map_map]
    apply List.Nodup.map _ List.nodup_range
    intro i j hij
    change i*k+i=j*k+j at hij
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) (by simpa only [Nat.mul_succ] using hij)
  exact ⟨G,hm.symm ▸ le_max_left n N,hs,hp,hN G G.edges hp (hm.symm ▸ le_max_right n N)⟩

end

#print axioms Checks.agreement
#print axioms Checks.large
#print axioms Checks.unbounded

/-! Run the same specialization over exact rationals, and compare both
answers with an independent exhaustive enumeration of all subsets. -/
abbrev Space := Driver.Memory (Driver.Space Unit ℚ) ℚ

def dirty : Space :=
  let e : Edge ℚ := (17,2,1,11/37)
  (fun _ => some 41, fun _ => e, fun _ => e, (),
    (fun _ => (123,[e],[e,e])), fun _ => some e)

def run (x : Input ℚ) (s : Space := default) : Run (Answers ℚ) :=
  small.observe x s

def subsets : Edges ℚ → List (Edges ℚ)
  | [] => [[]]
  | e :: E => let S := subsets E; S ++ S.map (e :: ·)

def valid (E P : Edges ℚ) : Bool :=
  P.all (fun e => E.contains e) && decide (P.map src).Nodup && decide (P.map dst).Nodup

def full (x : Input ℚ) (P : Edges ℚ) : Bool :=
  valid x.2 P && P.length == x.1.1 && P.length == x.1.2

def correct (x : Input ℚ) (a : Answers ℚ) : Bool :=
  let S := (subsets x.2).filter (valid x.2)
  let F := S.filter (full x)
  let minOK := match a.1 with
    | none => F.isEmpty
    | some M => full x M && F.all fun P => decide (total wt M ≤ total wt P)
  minOK && valid x.2 a.2 && S.all (fun P => decide (total wt P ≤ total wt a.2))

def verify (x : Input ℚ) : IO Unit := do
  if x.2.length > 16 then
    throw <| IO.userError "Exhaustive tests are limited to sixteen edges."
  let r := run x
  let t := run x dirty
  unless r.val == t.val && r.time == t.time do
    throw <| IO.userError s!"Scratch-dependent result on {repr x}"
  unless correct x r.val do
    throw <| IO.userError s!"Incorrect answer {repr r} on {repr x}"

def eps : ℚ := 1 / 2^240
def examples : List (Input ℚ) :=
  [((0,0),[]), ((0,8),[]), ((10^40,10^40),[]),
   ((2,2),[(0,0,0,5),(1,1,1,-1/2),(2,0,1,3),(3,1,0,1/2)]),
   ((2,2),[(13,0,1,-10),(73,0,0,-12),(41,1,0,-7)]),
   ((1,1),[(91,0,0,1/3),(7,0,0,1/3),(2,0,0,-2/3),(5,0,0,-2/3)]),
   ((2,2),[(7,0,0,1),(9,1,1,1),(8,1,0,1+eps),(3,0,1,1)]),
   ((10^36,10^36),[(2^400,2^92,1,-4),(45,2^92,34,3/7)]),
   ((3,3),[(7,0,0,9),(8,1,0,-4),(3,2,1,1),(15,2,2,0)]),
   ((3,2),[(11,0,0,1),(19,0,1,7),(4,1,0,3),(21,2,0,2)])]

def grid (n k : ℕ) : Input ℚ :=
  let es := (List.range (n*n)).filterMap fun i =>
    match k / 4^i % 4 with
    | 0 => none
    | 1 => some (i,i/n,i%n,(-3/2 : ℚ))
    | 2 => some (i,i/n,i%n,(0 : ℚ))
    | _ => some (i,i/n,i%n,(5/3 : ℚ))
  ((n,n),es)

def binary (k : ℕ) : Input ℚ :=
  let es := (List.range 9).filterMap fun i =>
    if k.testBit i then some (19-i,i/3,i%3,(i:ℚ)/3-1) else none
  ((3,3),es)

def checkAll : IO Unit := do
  for x in examples do verify x
  let r := run (examples[3]!)
  IO.println s!"Sample with size calculation and executed gate path: {repr r}"
  for k in [:256] do verify (grid 2 k)
  for k in [:512] do verify (binary k)
  IO.println s!"Checked {examples.length + 256 + 512} instances, two scratch states each."
end Checks

def main : IO Unit := Checks.checkAll
