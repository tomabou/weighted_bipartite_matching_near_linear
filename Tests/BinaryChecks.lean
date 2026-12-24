import BinaryNear.Main
import Mathlib.Data.Rat.Defs

/-!
Check the executed finite-size branch without constructing unused code.
The generic test program has the same complete real run as the integrated
one on the stated range. The test driver then evaluates this syntax over
exact rationals and independently enumerates all subsets.
-/
namespace BinaryChecks
open WM Machine Machine.Code

section
variable {W : Type} [Field W] [LinearOrder W]

def size (i : Input W) := (Direct.params W (i.2.length+(i.1.1+i.1.2))).1
def checkSize (b : Near.Plan) (L : ℕ) := if decide (5*b.D ≤ L) then true else false
def localMin (b : Near.Plan) (i : Input W) :=
  if checkSize b (size i) then i.2 else BinaryNear.quick i
def measure : Code W (@size W _) :=
  ((arg.snd.len.binary (arg.fst.fst.binary arg.fst.snd .plusI) .plusI).seq Direct.P.params).fst
def checkCode (b : Near.Plan) : Code W (checkSize b) :=
  branch (Near.P.cutoffWith b) (atom (.flag true)) (atom (.flag false))
def localCode (b : Near.Plan) : Code W (localMin (W:=W) b) :=
  (measure.pair arg).seq (branch (arg.fst.seq (checkCode b))
    arg.snd.snd (arg.snd.seq BinaryNear.P.quick))

def feasible (b : Near.Plan) (i : Input W) (s : Parallel.Buckets W) :=
  let x := Parallel.collapse i s
  (some (localMin b (i.1,x.1)),x.2)
def bestCode (b : Near.Plan) : Cmd W (Driver.free (feasible (W:=W) b)) :=
  Driver.P.free (Parallel.P.collapse.bind
    (.pure (((arg.fst.fst.pair arg.snd).seq (localCode b)).unary .some)))

def flip (b : W) (e : Edge W) : Edge W := (number e,src e,dst e,b-wt e)
def invert (b : W) (l : Edges W) := l.map (flip b)
def negated (b : W) (i : Input W) : Input W := (i.1,invert b i.2)
def check (d : ℕ × ℕ) (m : Edges W) :=
  if decide (m.length=d.1) && decide (m.length=d.2) then some m else none
def flipCode : Code W (fun x : W × Edge W => flip x.1 x.2) :=
  arg.snd.fst.pair (arg.snd.snd.fst.pair (arg.snd.snd.snd.fst.pair
    (arg.fst.binary arg.snd.snd.snd.snd .minus)))
def invertCode : Code W (fun x : W × Edges W => invert x.1 x.2) :=
  arg.snd.map ((arg.fst.fst.pair arg.snd).seq flipCode)
def negatedCode : Code W (fun x : Input W × W => negated x.2 x.1) :=
  arg.fst.fst.pair ((arg.snd.pair arg.fst.snd).seq invertCode)
def checkEnd : Code W (fun x : (ℕ × ℕ) × Edges W => check x.1 x.2) :=
  arg.snd.len.extend
    (branch ((arg.snd.binary arg.fst.fst.fst .eqI).binary
      (arg.snd.binary arg.fst.fst.snd .eqI) .andB) (arg.fst.snd.unary .some) (atom .none))
def answerCode : Code W (fun x : ((Input W × W) × Edges W) × Edges W =>
    (check x.1.1.1.1 (invert x.1.1.2 x.2),x.1.2)) :=
  ((arg.fst.fst.fst.fst.pair ((arg.fst.fst.snd.pair arg.snd).seq invertCode)).seq checkEnd).pair
    arg.fst.snd

abbrev Scratch (W : Type) := Driver.Memory (Parallel.Buckets W) W
def both (b : Near.Plan) (i : Input W) (s : Scratch W) :=
  let c := Algo.bonus i.2
  let m := Driver.free (feasible b) i s
  let r := Driver.free (feasible b) (negated c i) m.2
  ((check i.1 (invert c r.1),m.1),r.2)
def small (b : Near.Plan) : Cmd W (both (W:=W) b) :=
  (Cmd.pure (arg.snd.seq Program.bonus)).bind <|
    (Cmd.onInput arg.fst (bestCode b)).bind <|
      (Cmd.onInput (arg.fst.seq negatedCode) (bestCode b)).bind <|
        .pure answerCode
end

noncomputable section
open WM.Near
set_option exponentiation.threshold 8000
set_option maxRecDepth 20000
set_option maxHeartbeats 900000

theorem short (t : Plan) {G : Instance ℝ} (hp : ∃ m, Perfect G m) (hm : G.m ≤ 2^7600) :
    ¬ 5*t.D ≤ Near.level G.input := by
  have hh : G.m+1 ≤ 2^7601 := by
    have hu : 0<(2:ℕ)^7600 := by positivity
    rw [pow_succ]; omega
  have hl : Near.level G.input < 7680 := by
    by_contra! h
    have ha : (2:ℕ)^7680 ≤ 196608 * (G.m+1) :=
      (Nat.pow_le_pow_right (by decide) h).trans (parameters hp).2
    have hb : 196608 * (G.m+1) ≤ (2:ℕ)^(18+7601) := by
      rw [pow_add]; exact Nat.mul_le_mul (by decide) hh
    exact (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (by decide : 18+7601<7680)).not_ge
      (ha.trans hb)
  have := t.Hpos; have := t.large
  omega

theorem local_equal (t : Plan) {G : Instance ℝ} (hp : ∃ m, Perfect G m) (hm : G.m ≤ 2^7600) :
    localMin t G.input = BinaryNear.choose t G.input ∧
    (localCode t).time G.input = (BinaryNear.P.choose t).time G.input := by
  have ht := short t hp hm
  have hc : ¬ 5*t.D ≤ size G.input := ht
  have hd : checkSize t (size G.input) = false := by
    rw [checkSize,decide_eq_false hc]; rfl
  have hg : Near.test t (level G.input) = false := by
    simp only [Near.test,Near.assess,Gate.select,decide_eq_false ht,Bool.false_and]
  have he : (checkCode (W:=ℝ) t).time (size G.input) =
      (Near.P.test t).time (level G.input) := by
    unfold checkCode Near.P.test Near.P.cutoff
    rw [time_castFun,time_branch,time_branch]
    rw [decide_eq_false hc,decide_eq_false ht,if_neg (by decide : ¬false=true),
      if_neg (by decide : ¬false=true)]
    rfl
  constructor
  · simp only [localMin,BinaryNear.choose,hd,hg,Bool.false_eq_true,if_false]
  · simp only [localCode,BinaryNear.P.choose,time_seq,time_pair,time_branch,
      hd,hg,Bool.false_eq_true,if_false,he]
    rfl

theorem feasible_equal (t : Plan) (G : Instance ℝ) (s : Buckets)
    (hp : ∃ m, Perfect G m) (hm : G.m ≤ 2^7600) :
    Near.feasible (localMin t) G.input s = Near.feasible (BinaryNear.choose t) G.input s ∧
    (Near.P.feasible (localCode t)).time G.input s =
      (Near.P.feasible (BinaryNear.P.choose t)).time G.input s := by
  let D := Parallel.graph G (Parallel.winners G.r G.edges s)
  have h : D.m ≤ G.m := List.Sublist.length_le List.filter_sublist
  obtain ⟨m,hm'⟩ := hp
  obtain ⟨he,ht⟩ := local_equal t (G:=D)
    ⟨_,(Parallel.winners_minimal G s).perfect hm'⟩ (h.trans hm)
  have hi : (G.input.1,(Parallel.collapse G.input s).1)=D.input := rfl
  simp only [Near.feasible,Near.P.feasible,Cmd.time_bind,Cmd.time_pure,unary,time_seq,time_pair,hi,he,ht,and_self]

theorem best_equal (t : Plan) (G : Instance ℝ) (s : Near.Memory) (hm : 4*G.m ≤ 2^7600) :
    Near.best (localMin t) G.input s = Near.best (BinaryNear.choose t) G.input s ∧
    (Near.P.best (localCode t)).time G.input s =
      (Near.P.best (BinaryNear.P.choose t)).time G.input s := by
  have a := Mirror.layout_spec G s.1
  obtain ⟨he,ht⟩ := feasible_equal t a.graph s.2.2 ⟨_,a.liftPerfect (Matching.nil _)⟩
    (a.graph_size.trans hm)
  have hx : (Mirror.built G.input.2 s.1).1 = a.graph.input := rfl
  simp only [Near.best,Near.P.best,Driver.free,Driver.P.free,Cmd.time_before,Cmd.time_left,
    Cmd.time_right,Cmd.time_seq,hx,he,ht,and_self]

/-- Includes the two answers, the exact time, and the final scratch state. -/
theorem agreement (t : Plan) (G : Instance ℝ) (s : Near.Memory) (hm : 4*G.m ≤ 2^7600) :
    (small t).run G.input s = (BinaryNear.binaryProgram t).run G.input s := by
  let code := Near.P.both (localCode (W:=ℝ) t)
  let full := Near.P.both (BinaryNear.P.choose t)
  change code.run G.input s = full.run G.input s
  obtain ⟨he,ht⟩ := best_equal t G s hm
  obtain ⟨he',ht'⟩ := best_equal t (shifted G)
    (Near.best (BinaryNear.choose t) G.input s).2 (by rwa [shifted_size])
  have hx : Near.negated (Algo.bonus G.input.2) G.input = (shifted G).input := rfl
  have hv : Near.both (localMin t) G.input s = Near.both (BinaryNear.choose t) G.input s := by
    simp only [Near.both,hx,he,he']
  have hw : code.time G.input s = full.time G.input s := by
    simp only [code,full,Near.P.both,Cmd.time_bind,Cmd.time_onInput,Cmd.time_pure,
      hx,he,ht,he',ht']
  rw [← show Run.mk (code.run G.input s).val (code.time G.input s) = code.run G.input s from rfl,
      ← show Run.mk (full.run G.input s).val (full.time G.input s) = full.run G.input s from rfl]
  exact congrArg₂ Run.mk ((Cmd.value _ _ _).trans (hv.trans (Cmd.value _ _ _).symm)) hw

theorem large (t : Plan) : ∃ N, ∀ G : Instance ℝ,
    (∃ m, Perfect G m) → N ≤ G.m → Near.test t (level G.input)=true := by
  obtain ⟨H,hH⟩ := Near.passes_eventually t
  refine ⟨2^H,fun G hp hm => hH _ ?_⟩
  have ht := hm.trans ((Nat.le_add_right G.m _).trans (parameters hp).1)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp ht
end

#print axioms BinaryChecks.agreement
#print axioms BinaryChecks.large


/- The checks below follow the exhaustive tests in Tests/Checks.lean.
The driver, small branch and three scratch arrays used here are different.
-/
abbrev Space := Scratch ℚ
def dirty : Space :=
  let e : Edge ℚ := (17,2,1,11/37)
  (fun _ => some 41, fun _ => e, fun _ => e)
def run (plan : Near.Plan) (x : Input ℚ) (s : Space := default) : Run (Answers ℚ) :=
  (small plan).observe x s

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

def verify (plan : Near.Plan) (x : Input ℚ) : IO Unit := do
  if x.2.length > 16 then
    throw <| IO.userError "Exhaustive tests are limited to sixteen edges."
  let r := run plan x
  let t := run plan x dirty
  unless r.val == t.val && r.time == t.time do
    throw <| IO.userError s!"Scratch-dependent result on {repr x}"
  unless correct x r.val do
    throw <| IO.userError s!"Incorrect answer {repr r} on {repr x}"

def eps : ℚ := 1 / 2^240
def examples : List (Input ℚ) :=
  [((0,0),[]), ((0,8),[]), ((10^40,10^40),[]),
   ((2,2),[(0,0,0,5),(1,0,1,3),(2,1,0,1/2),(3,1,1,-1/2)]),
   ((2,2),[(13,0,1,-10),(73,0,0,-12),(41,1,0,-7)]),
   ((1,1),[(91,0,0,1/3),(7,0,0,1/3),(2,0,0,-2/3),(5,0,0,-2/3)]),
   ((2,2),[(7,0,0,1),(9,1,1,1),(8,1,0,1+eps),(3,0,1,1)]),
   ((10^36,10^36),[(2^400,2^92,1,-4),(45,2^92,34,3/7)]),
   ((3,3),[(7,0,0,9),(8,1,0,-4),(3,2,1,1),(15,2,2,0)]),
   ((3,2),[(11,0,0,1),(19,0,1,7),(4,1,0,3),(21,2,0,2)]),
   ((1,1),[(0,0,0,0),(1,0,0,0),(2^1024+3,0,0,0)]),
   ((2,2),[(0,0,0,1/2^512),(1,1,1,0),(2,0,1,0),(3,1,0,0)]),
   ((2,3),[(0,0,0,9),(2,1,2,-4),(4,0,1,-1/3),(5,1,1,-1/2)]),
   ((2,2),[(1,0,0,-1),(2,0,1,-1),(3,1,0,-1),(4,1,1,-1)]),
   ((3,3),[(17,0,0,0),(19,0,1,0),(21,1,0,0),(23,1,2,0),(25,2,2,0)]),
   ((3,3),[(17,0,0,9),(19,0,1,1/3),(21,1,0,2^54),(23,1,2,-2^55),(25,2,2,1/8)]),
   ((2,2),[(17,0,0,-2^500),(19,1,1,2^500),(21,0,1,eps),(23,1,0,0)]),
   ((5,5),(List.range 5).flatMap fun i => [(2*i,i,i,0),(2*i+1,i,(i+1)%5,0)])]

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
  for plan in ([⟨1,by decide⟩,⟨3,by decide⟩] : List Near.Plan) do
    for x in examples do verify plan x
    let r := run plan (examples[3]!)
    IO.println s!"Sample with gate and final assignment, k={plan.k}: {repr r}"
    for k in [:256] do verify plan (grid 2 k)
    for k in [:512] do verify plan (binary k)
    IO.println s!"Checked {examples.length + 256 + 512} instances at k={plan.k}, two scratch states each."
end BinaryChecks

def main : IO Unit := BinaryChecks.checkAll
