import WeightedMatching.Circulation.Programs

namespace WM.Circ.Program
open Machine Machine.Code
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

abbrev Choice (W : Type) := ℕ × Table × Search W × Option (Arc W) × Arc W
abbrev Find (W : Type) := ℕ × Graph W × Table × Search W
abbrev Phase (W : Type) := ℕ × Table × Arc W × Search W
abbrev Test (W : Type) := Phase W × Arc W

def prefer : Code W (fun x : Choice W =>
    Circ.prefer x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  branch ((arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.fst.pair arg.snd.snd.snd.snd))).seq eligible)
    (caseOpt arg.snd.snd.snd.fst (arg.snd.snd.snd.snd.unary .some)
      (branch (((arg.fst.fst.pair
        (arg.fst.snd.snd.fst.snd.pair arg.fst.snd.snd.snd.snd)).seq gain).binary
        ((arg.fst.fst.pair (arg.fst.snd.snd.fst.snd.pair arg.snd)).seq gain) .le)
        arg.fst.snd.snd.snd.fst (arg.fst.snd.snd.snd.snd.unary .some)))
    arg.snd.snd.snd.fst

def best : Code W (fun x : Find W => Circ.best x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  scan (B := Option (Arc W)) (A := Item W) arg.snd.fst (atom .none)
    ((arg.fst.fst.pair (arg.fst.snd.snd.fst.pair (arg.fst.snd.snd.snd.pair
      (((arg.fst.fst.pair (arg.fst.snd.snd.fst.pair (arg.fst.snd.snd.snd.pair
        (arg.snd.fst.pair (arg.snd.snd.pair (atom (.flag true))))))).seq prefer).pair
        (arg.snd.snd.pair (atom (.flag false))))))).seq prefer)

def finish : Code W (fun x : Phase W => Circ.finish x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst.fst)).seq inc).pair
    ((arg.fst.pair (arg.snd.snd.snd.fst.pair (arg.snd.snd.snd.snd.pair
      ((arg.fst.pair (arg.snd.snd.snd.snd.pair arg.snd.snd.fst)).seq gain)))).seq shift)

def extendS : Code W (fun x : ℕ × Search W × Arc W => Circ.extend x.1 x.2.1 x.2.2) :=
  (((arg.snd.snd.seq head).pair ((arg.fst.pair
    ((((arg.snd.fst.fst.pair (arg.snd.snd.seq tail)).seq lookup).binary
      (atom .empty) .getD).pair arg.snd.snd)).seq send)).binary arg.snd.fst.fst .cons).pair
    ((arg.fst.pair (arg.snd.fst.fst.pair (arg.snd.fst.snd.pair
      ((atom .zero).binary ((arg.fst.pair (arg.snd.fst.snd.pair arg.snd.snd)).seq gain)
        .minus)))).seq shift)

def test : Code W (fun x : Test W =>
    if decide (Circ.gain x.1.1 x.1.2.2.2.2 x.1.2.2.1 ≤ 0-Circ.gain x.1.1 x.1.2.2.2.2 x.2)
    then Sum.inr (Circ.finish x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2)
    else .inl (Circ.extend x.1.1 x.1.2.2.2 x.2)) :=
  branch (((arg.fst.fst.pair (arg.fst.snd.snd.snd.snd.pair arg.fst.snd.snd.fst)).seq gain).binary
    ((atom .zero).binary ((arg.fst.fst.pair (arg.fst.snd.snd.snd.snd.pair arg.snd)).seq gain)
      .minus) .le)
    (.inr (arg.fst.seq finish))
    (.inl ((arg.fst.fst.pair (arg.fst.snd.snd.snd.pair arg.snd)).seq extendS))

def phase : Code W (fun x : Work W × Search W => (x.1.1,x.1.2.2.1,x.1.2.2.2,x.2)) :=
  arg.fst.fst.pair (arg.fst.snd.snd.fst.pair (arg.fst.snd.snd.snd.pair arg.snd))

def step : Code W (fun x : Work W × Search W => Circ.step x.1 x.2) :=
  caseOpt ((arg.snd.fst.pair (arg.fst.snd.snd.snd.seq tail)).seq lookup)
    (caseOpt ((arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.fst.snd.snd.fst.pair arg.snd))).seq best)
      (.inr (phase.seq finish))
      (((arg.fst.seq phase).pair arg.snd).seq test))
    (.inr (((arg.fst.fst.fst.pair
      (((arg.fst.fst.fst.pair (arg.snd.pair arg.fst.fst.snd.snd.snd.fst)).seq inc).pair
        arg.fst.fst.snd.snd.snd)).seq send).pair arg.fst.snd.snd))

abbrev Grow (W : Type) := ℕ × Graph W × State W × Item W

def raise : Code W (fun x : Grow W => Circ.raise x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  ((arg.fst.pair (arg.snd.snd.fst.snd.pair arg.snd.snd.snd)).seq orient).extend
    (caseSum (loop (A := Search W) (B := State W)
      (((nat 2).binary arg.fst.snd.fst.len .mulI).binary (atom .oneI) .plusI)
      ((((arg.snd.seq head).pair arg.fst.snd.snd.fst.fst).binary (atom .nil) .cons).pair
        arg.fst.snd.snd.fst.snd)
      (((arg.fst.fst.fst.pair (arg.fst.fst.snd.fst.pair
        (arg.fst.fst.snd.snd.fst.fst.pair arg.fst.snd))).pair arg.snd).seq step))
      arg.fst.fst.snd.snd.fst arg.snd)

abbrev Digit (W : Type) := ℕ × Graph W × ℕ × State W

def tick : Code W (fun x : Digit W => Circ.tick x.1 x.2.1 x.2.2) :=
  (arg.snd.snd.fst.binary (nat 2) .divI).extend
    (arg.snd.pair (scan (B := State W) (A := Item W) arg.fst.snd.fst
      (((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.fst.snd.snd.snd.fst)).seq double).pair
        arg.fst.snd.snd.snd.snd)
      (branch ((arg.fst.snd.pair arg.snd.snd.snd).seq digit)
        ((arg.fst.fst.fst.pair (arg.fst.fst.snd.fst.pair arg.snd)).seq raise)
        arg.snd.fst)))

def power : Code W (fun n : ℕ => 2^n) :=
  (times arg (atom .oneI) (arg.snd.binary (nat 2) .mulI)).castFun (by
    intro n
    change (fun k => k*2)^[n] 1 = 2^n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ])

def run : Code W (fun x : ℕ × Graph W => Circ.run x.1 x.2) :=
  (times (A := ℕ × State W) arg.fst
    ((arg.fst.seq power).pair ((atom .empty).pair (atom .empty)))
    ((arg.fst.fst.pair (arg.fst.snd.pair arg.snd)).seq tick)).snd

end WM.Circ.Program
