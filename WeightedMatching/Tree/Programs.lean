import WeightedMatching.Tree.Kernel
import WeightedMatching.Insertion

/-! Costed implementation of the forest kernel. All tables are scanned lists. -/
namespace WM.Tree.P
open Machine Machine.Code

variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def keys : Code W (@K.keys W) :=
  .scan (Γ := KernelIn W) (B := List ℕ) (A := Arc W) (l := Prod.fst) (z := fun x => x.2.map Prod.fst)
    (f := fun x => src x.2.2.1 :: dst x.2.2.1 :: x.2.1)
    arg.fst (arg.snd.map (A := ℕ × W) (b := fun x => x.2.1) arg.snd.fst)
    (arg.snd.snd.fst.snd.fst.binary
      (arg.snd.snd.fst.snd.snd.fst.binary arg.snd.fst .cons) .cons)

def blank : Code W (@K.blank W _) :=
  .map (l := fun l => l) (b := fun x => (x.2,x.2,0)) arg
    (arg.snd.pair (arg.snd.pair (.atom .zero)))

def lookup : Code W (fun x : Records W × ℕ => K.lookup x.1 x.2) :=
  .scan (Γ := Records W × ℕ) (A := Record W) (B := ℕ × W) (l := Prod.fst) (z := fun x => (x.2,0))
    (f := fun x => if decide (x.2.2.1 = x.1.2) then x.2.2.2 else x.2.1)
    arg.fst (arg.snd.pair (.atom .zero))
    (.branch (arg.snd.snd.fst.binary arg.fst.snd .eqI) arg.snd.snd.snd arg.snd.fst)

def val : Code W (fun x : Records W × ℕ => K.val x.1 x.2) := lookup.snd

abbrev Link (W : Type) := Records W × ((ℕ × W) × ℕ × W) × W

def update : Code W (fun x : Link W × Record W =>
    K.update x.1.2.1.1.1 x.1.2.1.2.1
      (x.1.2.2 - (x.1.2.1.1.2 - x.1.2.1.2.2)) x.2) :=
  .branch (arg.snd.snd.fst.binary arg.fst.snd.fst.fst.fst .eqI)
    (arg.snd.fst.pair (arg.fst.snd.fst.snd.fst.pair
      (arg.snd.snd.snd.binary (arg.fst.snd.snd.binary
        (arg.fst.snd.fst.fst.snd.binary arg.fst.snd.fst.snd.snd .minus) .minus) .plus))) arg.snd

def attach : Code W (fun x : Link W => K.attach x.1 x.2.1 x.2.2) :=
  .branch (arg.snd.fst.fst.fst.binary arg.snd.fst.snd.fst .eqI)
    arg.fst (arg.fst.map update)

def data : Code W (fun x : Option ℕ × Arc W => K.data x.1 x.2) :=
  .caseOpt arg.fst arg.snd.fst.snd.snd.snd
    (.branch (arg.snd.binary arg.fst.snd.fst.fst .eqI) (.atom .one) (.atom .zero))

def connect : Code W (fun x : Option ℕ × Records W × Arc W =>
    K.connect x.1 x.2.1 x.2.2) :=
  (arg.snd.fst.pair ((((arg.snd.fst.pair arg.snd.snd.fst.snd.fst).seq lookup).pair
    ((arg.snd.fst.pair arg.snd.snd.fst.snd.snd.fst).seq lookup)).pair
    ((arg.fst.pair arg.snd.snd).seq data))).seq attach

abbrev Build (W : Type) := List (Arc W) × List ℕ × Option ℕ

def build : Code W (fun x : Build W => K.build x.1 x.2.1 x.2.2) :=
  .scan (Γ := Build W) (A := Arc W) (B := Records W) (l := Prod.fst) (z := fun x => K.blank x.2.1)
    (f := fun x => K.connect x.1.2.2 x.2.1 x.2.2)
    arg.fst (arg.snd.fst.seq blank) ((arg.fst.snd.snd.pair arg.snd).seq connect)

def dropAt : Code W (fun x : Records W × Arc W => K.dropAt x.1 x.2) :=
  ((arg.fst.pair arg.snd.fst.snd.fst).seq val).binary
    ((arg.fst.pair arg.snd.fst.snd.snd.fst).seq val) .minus

def mag : Code W (@K.mag W _ _ _) :=
  .branch ((atom .zero).binary arg .le) arg ((atom .zero).binary arg .minus)

abbrev Measure (W : Type) := List (Arc W) × Records W × Bool

def measure : Code W (fun x : Measure W => K.measure x.1 x.2.1 x.2.2) :=
  .scan (Γ := Measure W) (A := Arc W) (B := W) (l := Prod.fst) (z := fun _ => 0)
    (f := fun x => x.2.1 + x.2.2.2 * K.mag
      ((if x.1.2.2 then wt x.2.2.1 else 0) - K.dropAt x.1.2.1 x.2.2))
    arg.fst (.atom .zero) (arg.snd.fst.binary (arg.snd.snd.snd.binary
      (((branch arg.fst.snd.snd arg.snd.snd.fst.snd.snd.snd (.atom .zero)).binary
        ((arg.fst.snd.fst.pair arg.snd.snd).seq dropAt) .minus).seq mag) .times) .plus)

def evaluate : Code W (fun x : Charges W × Records W => K.evaluate x.1 x.2) :=
  .scan (Γ := Charges W × Records W) (A := ℕ × W) (B := W) (l := Prod.fst) (z := fun _ => 0)
    (f := fun x => x.2.1 + x.2.2.2 * K.val x.1.2 x.2.2.1)
    arg.fst (.atom .zero) (arg.snd.fst.binary (arg.snd.snd.snd.binary
      ((arg.fst.snd.pair arg.snd.snd.fst).seq val) .times) .plus)

def negate : Code W (@K.negate W _ _) :=
  .map (A := Record W) (B := Record W) (l := fun l => l) (b := fun x => (x.2.1,x.2.2.1,0-x.2.2.2)) arg
    (arg.snd.fst.pair (arg.snd.snd.fst.pair ((atom .zero).binary arg.snd.snd.snd .minus)))

def orient : Code W (fun x : Candidate W => K.orient x.1 x.2.1 x.2.2) :=
  .branch ((atom .zero).binary arg.snd.fst .le) arg
    ((arg.fst.seq negate).pair (((atom .zero).binary arg.snd.fst .minus).pair arg.snd.snd))

def assess : Code W (fun x : KernelIn W × Records W => K.assess x.1 x.2) :=
  (arg.snd.pair (((arg.fst.snd.pair arg.snd).seq evaluate).pair
    ((arg.fst.fst.pair (arg.snd.pair (.atom (.flag false)))).seq measure))).seq orient

def better : Code W (fun x : Candidate W × Candidate W => K.better x.1 x.2) :=
  .branch (arg.snd.snd.snd.binary (atom .zero) .le) arg.fst
    (.branch ((arg.snd.snd.fst.binary arg.fst.snd.snd .times).binary
      (arg.fst.snd.fst.binary arg.snd.snd.snd .times) .le) arg.fst arg.snd)

def winner : Code W (fun l : List (Candidate W) => K.winner l) :=
  .scan (l := fun l => l) (z := fun _ => ([],0,1)) (f := fun x => K.better x.2.1 x.2.2)
    arg ((atom .nil).pair ((atom .zero).pair (atom .one))) (arg.snd.seq better)

def test : Code W (fun x : (KernelIn W × List ℕ) × Arc W =>
    K.assess x.1.1 (K.build x.1.1.1 x.1.2 (some (number x.2.1)))) :=
  (arg.fst.fst.pair ((arg.fst.fst.fst.pair
    (arg.fst.snd.pair (arg.snd.fst.fst.unary .some))).seq build)).seq assess

def directions : Code W (fun x : KernelIn W × List ℕ => K.directions x.1 x.2) :=
  (arg.fst.fst.map test).seq winner

def result : Code W (fun x : (KernelIn W × List ℕ) × Records W =>
    (x.2,K.measure x.1.1.1 x.2 true,K.directions x.1.1 x.1.2)) :=
  arg.snd.pair (((arg.fst.fst.fst.pair (arg.snd.pair (.atom (.flag true)))).seq measure).pair
    (arg.fst.seq directions))

def sortedKernel : Code W (fun x : KernelIn W => K.sortedKernel x) :=
  keys.extend (((arg.fst.fst.pair (arg.snd.pair (.atom .none))).seq build).extend result)

def cmp : Code W (fun x : Arc W × Arc W => decide (x.2.2 ≤ x.1.2)) :=
  arg.snd.snd.binary arg.fst.snd .le

def sort : Code W (fun l : List (Arc W) => K.sort l) :=
  insertion (r := fun a b : Arc W => b.2 ≤ a.2) cmp

def solve : Code W (fun I : KernelIn W => K.solve I) :=
  ((arg.fst.seq sort).pair arg.snd).seq sortedKernel

end WM.Tree.P
