import WeightedMatching.Wire.Costs

namespace WM.Wire.P
open Machine Machine.Code

variable {W : Type} [Field W] [LinearOrder W] [IsStrictOrderedRing W]

def desired : Code W (fun x : Action W × Tag W => Wire.desired x.1 x.2) :=
  caseSum arg.fst
    ((arg.fst.snd.fst.binary arg.snd .plus).pair (arg.fst.snd.snd.binary (arg.snd.seq mag) .plus))
    (caseOpt arg.snd ((atom .zero).pair (atom .zero)) arg.fst.fst.snd)

def target : Code W (fun x : Action W × Link W => Wire.target x.1 x.2) :=
  caseSum arg.fst
    (arg.fst.snd.fst.pair arg.fst.snd.snd.fst)
    (arg.snd.binary (arg.fst.snd.fst.pair arg.fst.snd.snd.fst) .getD)

def compensate : Code W (fun x : (ℕ × W) × Tag W × Tag W => Wire.compensate x.1 x.2.1 x.2.2) :=
  arg.fst.fst.pair (arg.fst.snd.pair
    ((arg.snd.fst.fst.binary (arg.fst.snd.binary arg.snd.snd.fst .times) .minus).pair
      (arg.snd.fst.snd.binary ((arg.fst.snd.seq mag).binary arg.snd.snd.snd .times) .minus)))

abbrev Job (W : Type) (h : ℕ) := ℕ × Bank W h × ℕ × Action W × Raw W

def editLink (h : ℕ) : Code W (fun x : Job W (h+1) =>
    Wire.editLink x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2.1) :=
  ((arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd.fst)).seq readLink).extend
    (((arg.fst.snd.snd.snd.fst.pair arg.snd).seq target).extend
      ((arg.snd.pair
        (((arg.fst.fst.snd.snd.snd.fst.pair
          ((arg.fst.fst.fst.pair (arg.fst.fst.snd.fst.pair arg.fst.fst.snd.snd.fst)).seq
            (atNode (h+1)))).seq desired).pair
          ((arg.fst.fst.fst.pair (arg.fst.fst.snd.fst.snd.pair arg.snd.fst)).seq
            (atNode h)))).seq compensate))

def changeCell (h : ℕ) : Code W (fun x : ℕ × Bank W (h+1) × ℕ × Link W =>
    Wire.changeCell x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  ((arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq install).pair arg.snd.fst.snd

def edit (h : ℕ) : Code W (fun x : Job W (h+1) =>
    Wire.edit x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  (arg.fst.pair
    (((arg.fst.pair
      (((arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair (atom .none)))).seq
        (write (h+1))).pair (arg.snd.snd.fst.pair (editLink h)))).seq (changeCell h)).pair
      (arg.snd.snd.fst.pair arg.snd.snd.snd.snd))).seq (write (h+1))

end WM.Wire.P
