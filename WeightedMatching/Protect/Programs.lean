import WeightedMatching.Protect.Scoring

namespace WM.Protect.P
open Scale Robust Lift Expansion Machine Machine.Code Trie Tree
noncomputable section
variable {F : UnitPrice} (p : Code ℝ F)

def liftEdge : Code ℝ Protect.liftEdge :=
  (arg.snd.fst.fst.pair (arg.snd.fst.snd.fst.pair
    (arg.snd.fst.snd.snd.fst.pair arg.fst))).pair arg.snd.snd

def width : Code ℝ (fun x : Task × ℕ =>
    trial (2^x.1.1.2.1) (Protect.theta x.1.2.2) x.2) :=
  ((arg.fst.snd.snd.seq theta).binary
    ((arg.fst.fst.snd.fst.seq powTwo).seq (powW 7)) (.quotient (div_zero (G₀ := ℝ)))).binary
      (arg.snd.seq powTwo) .times

def build : Code ℝ (fun x : Task × ℝ =>
    ((x.1.1,x.1.2.1,x.1.2.2.map Protect.liftEdge),Protect.theta x.1.2.2,x.2)) :=
  (arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.fst.snd.snd.map (arg.snd.seq liftEdge)))).pair
    ((arg.fst.snd.snd.seq theta).pair arg.snd)

def launch : Code ℝ (fun x : Task × ℝ =>
    let a := ((x.1.1,x.1.2.1,x.1.2.2.map Protect.liftEdge),Protect.theta x.1.2.2,x.2)
    Protect.score x.1.1.1 x.2 x.1.2.2 (Protect.compute F a)) :=
  (arg.fst.fst.fst.pair (arg.snd.pair
    (arg.fst.snd.snd.pair (build.seq (compute p))))).seq score

def runTrial : Code ℝ (fun x : Task × ℕ => Protect.runTrial F x.1 x.2) :=
  (arg.fst.pair width).seq (launch p)

def remaining : Code ℝ (fun x : Schedule × ℕ => Protect.remaining x.1 x.2) :=
  let a : Code ℝ (fun x : Schedule × ℕ => x.1.2.2.2.2) := arg.fst.snd.snd.snd.snd
  let L : Code ℝ (fun x : Schedule × ℕ => x.1.2.1) := arg.fst.snd.fst
  let k : Code ℝ (fun x : Schedule × ℕ => x.1.2.2.2.1) := arg.fst.snd.snd.snd.fst
  let b := ((nat 3).binary ((atom .oneI).binary
    ((nat 2).binary ((nat 8).binary L .mulI) .mulI) .plusI) .mulI).binary a .mulI
  ((((nat 2).binary a .mulI).binary b .plusI).binary k .mulI).binary arg.snd .minusI

def keep : Code ℝ (fun x : ℕ × Pick × Pick => Protect.keep x.1 x.2.1 x.2.2) :=
  branch ((arg.snd.snd.snd.fst.len.binary arg.fst .leI).binary
    ((arg.snd.fst.snd.snd.binary arg.snd.snd.snd.snd .le).unary .negB) .andB)
    arg.snd.snd arg.snd.fst

abbrev InputT := Task × ℕ
abbrev RoundT := InputT × Pick × ℕ

def oneTrial : Code ℝ (fun x : RoundT =>
    Protect.keep (Protect.remaining x.1.1.1 x.1.2) x.2.1 (Protect.runTrial F x.1.1 x.2.2)) :=
  (((arg.fst.fst.fst.pair arg.fst.snd).seq remaining).pair
    (arg.snd.fst.pair ((arg.fst.fst.pair arg.snd.snd).seq (runTrial p)))).seq keep

def loopCount : Code ℝ (fun x : InputT => List.range (12*x.1.1.2.1+1)) :=
  (((nat 12).binary arg.fst.fst.snd.fst .mulI).binary (atom .oneI) .plusI).seq Code.range

def select : Code ℝ (fun x : InputT => Protect.select F x.1 x.2) :=
  let z : Code ℝ (fun x : InputT => Protect.baseline x.1.2.2) := arg.fst.snd.snd.seq baseline
  branch ((arg.fst.snd.snd.seq theta).binary (atom .zero) .le)
    z (scan loopCount z (oneTrial p))

def result : Code ℝ (fun x : FirstOut × Pick => Protect.result x.1 x.2) :=
  (arg.fst.fst.pair arg.snd.fst).pair
    (((arg.fst.snd.fst.map arg.snd.snd).append arg.snd.snd.fst).pair arg.snd.snd.snd)

def solve : Code ℝ (Protect.solve F) :=
  (firstPass p).extend ((arg.snd.pair
    (((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.snd.snd)).pair
      arg.snd.snd.fst.len).seq (select p))).seq result)

end
end WM.Protect.P
