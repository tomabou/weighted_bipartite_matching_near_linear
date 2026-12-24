import WeightedMatching.Combinators
import WeightedMatching.Algorithm

/-! Compiling all list operations to single-cell scans. -/
namespace WM.Program
open Machine Machine.Code

variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def covered : Code W (fun x : Edges W × ℕ => Algo.covered x.1 x.2) :=
  .scan (l := Prod.fst) (z := fun _ => false)
    (f := fun x => x.2.1 || decide (src x.2.2 = x.1.2))
    arg.fst (.atom (.flag false))
    (arg.snd.fst.binary (arg.snd.snd.snd.fst.binary arg.fst.snd .eqI) .orB)

def mate : Code W (fun x : Edges W × ℕ => Algo.mate x.1 x.2) :=
  .scan (l := Prod.fst) (z := fun _ => none)
    (f := fun x => if decide (dst x.2.2 = x.1.2) then some x.2.2 else x.2.1)
    arg.fst (.atom .none)
    (.branch (arg.snd.snd.snd.snd.fst.binary arg.fst.snd .eqI)
      (arg.snd.snd.unary .some) arg.snd.fst)

def removeAt : Code W (fun x : Edges W × ℕ => WM.removeAt x.1 x.2) :=
  .filter (l := Prod.fst) (b := fun x => !(decide (dst x.2 = x.1.2))) arg.fst
    ((arg.snd.snd.snd.fst.binary arg.fst.snd .eqI).unary .negB)

def resetRow : Code W (fun x : (Edges W × Phase W) × Row W =>
    (x.2.1, Algo.slack x.2, if Algo.covered x.1.1 (src x.2.1) then none else some x.1.1,
      false)) :=
  arg.snd.fst.pair (arg.snd.snd.fst.pair
    ((.branch ((arg.fst.fst.pair arg.snd.fst.snd.fst).seq covered)
      (.atom .none) (arg.fst.fst.unary .some) : Code W _).pair (.atom (.flag false))))

def reset : Code W (fun x : Edges W × Phase W => Algo.reset x.1 x.2) :=
  arg.snd.fst.pair (arg.snd.snd.map resetRow)

def extendRow : Code W (fun x : (Edge W × Edges W × Phase W) × Row W =>
    Algo.extendRow x.1.1 x.1.2.1 x.2) :=
  arg.snd.fst.pair (arg.snd.snd.fst.pair
    ((branch (arg.snd.fst.snd.fst.binary arg.fst.fst.snd.fst .eqI)
      (arg.fst.snd.fst.unary .some) arg.snd.snd.snd.fst).pair
        ((arg.snd.fst.snd.snd.fst.binary arg.fst.fst.snd.snd.fst .eqI).binary
          arg.snd.snd.snd.snd .orB)))

def grow : Code W (fun x : Edge W × Edges W × Phase W => Algo.extend x.1 x.2.1 x.2.2) :=
  arg.snd.snd.fst.pair (arg.snd.snd.snd.map extendRow)

def eligible : Code W (@Algo.eligible W) :=
  (arg.snd.snd.fst.unary .present).binary (arg.snd.snd.snd.unary .negB) .andB

def prefer : Code W (fun x : (Option (Row W) × Row W) × Row W =>
    if decide (Algo.slack x.2 ≤ Algo.slack x.1.2) then x.1.1 else some x.1.2) :=
  .branch (arg.snd.snd.fst.binary arg.fst.snd.snd.fst .le)
    arg.fst.fst (arg.fst.snd.unary .some)

def select : Code W (fun x : Option (Row W) × Row W => Algo.select x.1 x.2) :=
  .branch (arg.snd.seq eligible)
    (.caseOpt arg.fst (arg.snd.unary .some) prefer)
    arg.fst

def closest : Code W (@Algo.closest W _) :=
  .scan (l := fun l => l) (z := fun _ => none) (f := fun x => Algo.select x.2.1 x.2.2)
    arg (.atom .none) (arg.snd.seq select)

def updateRow : Code W (fun x : (W × Phase W) × Row W => Algo.updateRow x.1.1 x.2) :=
  let t : Code W (fun x : (W × Phase W) × Row W =>
      if (Algo.path x.2).isSome then Algo.slack x.2 - x.1.1 else Algo.slack x.2) :=
    .branch (arg.snd.snd.snd.fst.unary .present)
      (arg.snd.snd.fst.binary arg.fst.fst .minus) arg.snd.snd.fst
  arg.snd.fst.pair ((branch arg.snd.snd.snd.snd (t.binary arg.fst.fst .plus) t).pair
    (arg.snd.snd.snd.fst.pair arg.snd.snd.snd.snd))

def shift : Code W (fun x : W × Phase W => Algo.shift x.1 x.2) :=
  (arg.snd.fst.binary arg.fst .minus).pair (arg.snd.snd.map updateRow)

end WM.Program
