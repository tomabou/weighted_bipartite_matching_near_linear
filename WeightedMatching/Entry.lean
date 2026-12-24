import WeightedMatching.Bonus
import WeightedMatching.LoopTime

/-! Input handling, choice of objective, fuel calculation and output checks. -/
namespace WM.Program
open Machine Machine.Code

variable {W : Type} [AddCommGroup W] [One W] [Mul W] [Div W] [LinearOrder W]

def absCode : Code W (@Algo.magnitude W _ _) :=
  .branch ((atom .zero).binary arg .le) arg ((atom .zero).binary arg .minus)

def mass : Code W (@Algo.mass W _ _) :=
  .scan (l := fun x => x) (z := fun _ => 0)
    (f := fun x => x.2.1 + Algo.magnitude (wt x.2.2))
    arg (.atom .zero) (arg.snd.fst.binary (arg.snd.snd.snd.snd.snd.seq absCode) .plus)

def bonus : Code W (@Algo.bonus W _ _ _) :=
  mass.seq ((atom .one).binary (arg.binary arg .plus) .plus)

abbrev Config (W : Type) := Bool × W

def score (z : Config W) (e : Edge W) : W := if z.1 then Algo.adjusted z.2 e else wt e

def scoreCode : Code W (fun x : Config W × Edge W => score x.1 x.2) :=
  .branch arg.fst.fst (arg.fst.snd.binary arg.snd.snd.snd.snd .minus)
    arg.snd.snd.snd.snd

def highStep : Code W (fun x : (Config W × Edges W) × W × Edge W =>
    if decide (score x.1.1 x.2.2 ≤ x.2.1) then x.2.1 else score x.1.1 x.2.2) :=
  let q := (arg (Γ := (Config W × Edges W) × W × Edge W)).fst.fst.pair arg.snd.snd
  .branch ((q.seq scoreCode).binary arg.snd.fst .le) arg.snd.fst (q.seq scoreCode)

def highest : Code W (fun x : Config W × Edges W => Algo.highest x.2 (score x.1)) :=
  .scan (l := Prod.snd) (z := fun _ => 0) arg.snd (.atom .zero) highStep

def makeRow : Code W (fun x : ((Config W × Edges W) × W) × Edge W =>
    (x.2, x.1.2 - score x.1.1.1 x.2, (none : Option (Edges W)), false)) :=
  arg.snd.pair ((arg.fst.snd.binary ((arg.fst.fst.fst.pair arg.snd).seq scoreCode) .minus).pair
    ((atom .none).pair (atom (.flag false))))

def prepare : Code W (fun x : Config W × Edges W =>
    Algo.seed x.2 (score x.1) (Algo.highest x.2 (score x.1))) :=
  highest.extend (g := fun x => Algo.seed x.1.2 (score x.1.1) x.2)
    ((arg.snd.pair (arg.fst.snd.map makeRow)).pair (atom .nil))

def minI : Code W (fun x : ℕ × ℕ => min x.1 x.2) :=
  (branch (atom (W := W) .leI) arg.fst arg.snd).castFun
    (by intro x; simp [min_def])

def budget (x : Input W) := min x.2.length (min x.1.1 x.1.2) + 1

def fuel : Code W (@budget W) :=
  ((arg.snd.len.pair (arg.fst.seq minI)).seq minI).binary (atom .oneI) .plusI

end WM.Program
