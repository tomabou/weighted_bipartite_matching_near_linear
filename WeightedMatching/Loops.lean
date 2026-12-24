import WeightedMatching.ScanTime
import WeightedMatching.Correct

namespace WM.Program
open Machine Machine.Code

variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

abbrev Visit (W : Type) := (Edges W × Phase W) × Row W

def visitShift : Code W (fun x : Visit W => Algo.shift (Algo.slack x.2) x.1.2) :=
  (arg.snd.snd.fst.pair arg.fst.snd).seq shift

def visitPath : Code W (fun x : Visit W => (Algo.path x.2).getD []) :=
  arg.snd.snd.snd.fst.binary (.atom .nil) .getD

def visitMate : Code W (fun x : Visit W => Algo.mate x.1.1 (dst x.2.1)) :=
  (arg.fst.fst.pair arg.snd.fst.snd.snd.fst).seq mate

def visitSwap : Code W (fun x : Visit W =>
    x.2.1 :: WM.removeAt ((Algo.path x.2).getD []) (dst x.2.1)) :=
  arg.snd.fst.binary ((visitPath.pair arg.snd.fst.snd.snd.fst).seq removeAt) .cons

def visitGrow : Code W (fun x : Visit W × Edge W =>
    Algo.extend x.2 (x.1.2.1 :: WM.removeAt ((Algo.path x.1.2).getD []) (dst x.1.2.1))
      (Algo.shift (Algo.slack x.1.2) x.1.1.2)) :=
  (arg.snd.pair ((arg.fst.seq visitSwap).pair (arg.fst.seq visitShift))).seq grow

def takeRow : Code W (fun x : Visit W => Algo.takeRow x.1.1 x.1.2 x.2) :=
  .branch (arg.fst.snd.fst.binary arg.snd.snd.fst .le)
    (.inr (.inr arg.fst.fst))
    (.caseOpt visitMate
      (.inr (.inl (visitShift.pair (arg.snd.fst.binary visitPath .cons))))
      (.inl visitGrow))

def step : Code W (fun x : Edges W × Phase W => Algo.step x.1 x.2) :=
  .caseOpt (arg.snd.snd.seq closest) (.inr (.inr arg.fst)) takeRow

def searchLoop : Code W (fun x : ℕ × Stage W =>
    iterate (Algo.step x.2.2) x.1 (Algo.reset x.2.2 x.2.1)) :=
  .loop (n := Prod.fst) (z := fun x : ℕ × Stage W => Algo.reset x.2.2 x.2.1)
    (f := fun t => Algo.step t.1.2.2 t.2)
    arg.fst ((arg.snd.snd.pair arg.snd.fst).seq reset)
    ((arg.fst.snd.snd.pair arg.snd).seq step)

def round : Code W (fun x : ℕ × Stage W => Algo.round x.1 x.2) :=
  .caseSum searchLoop (.inr arg.fst.snd.snd) arg.snd

end WM.Program
