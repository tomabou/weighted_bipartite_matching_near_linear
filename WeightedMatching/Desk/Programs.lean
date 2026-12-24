import WeightedMatching.Desk.Edits
import WeightedMatching.Root.Programs
namespace WM.Desk.P
open Machine Machine.Code Root
noncomputable section

def unit (h : ℕ) : Code ℝ (fun a : ℕ × ℝ => Desk.unit a.1 h a.2) :=
  ((arg.snd.seq Direct.P.eta).binary ((arg.fst.seq (powI h)).seq toWeight) (.quotient (div_zero (G₀ := ℝ)))).castFun
    (fun a => by simp [Desk.unit,Forest.colors]; rfl)

def threshold : Code ℝ (fun a : ℝ × ℕ × Cell => Desk.threshold a.1 a.2.1 a.2.2) :=
  arg.snd.fst.pair ((atom .zero).binary (arg.fst.binary arg.snd.snd.snd.snd (.quotient (div_zero (G₀ := ℝ)))) .minus)
def raw : Code ℝ (fun a : ℝ × ℕ × Option Cell => a.2.2.map (Desk.threshold a.1 a.2.1)) :=
  (caseOpt arg.snd.snd (atom .none) (((arg.fst.fst.pair
    (arg.fst.snd.fst.pair arg.snd)).seq threshold).unary .some)).castFun
    (by rintro ⟨a,i,_|c⟩ <;> rfl)

abbrev Line (h : ℕ) (A : Type) := ℕ × ℕ × ℝ × Mem h × A
def install (h : ℕ) : Code ℝ (fun a : Line h Plan =>
    Desk.install a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  ((arg.snd.fst.pair arg.snd.snd.snd.snd.fst).seq Root.P.loc).extend
    (let w := arg.fst.fst
     let y := arg.fst.snd.snd.snd.fst
     let m := arg.fst.snd.snd.snd.snd.snd
     let p := (arg.fst.snd.snd.fst.pair (arg.snd.pair m)).seq raw
     ((w.pair (y.fst.pair (arg.snd.pair p))).seq (Forest.P.reset h)).pair
       ((w.pair (y.snd.pair (arg.snd.pair m))).seq Trie.P.write))
def store (h : ℕ) : Code ℝ (fun a : Line h Plans =>
    Desk.store a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  backward arg.snd.snd.snd.snd arg.snd.snd.snd.fst
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.fst.snd.snd.fst.pair arg.snd))).seq (install h))

abbrev Seed := ℕ × ℕ × ℕ × ℝ × ListE
def first : Code ℝ (fun l : ListE => l.map (fun e => (e,some ((e,1,1):Cell)))) :=
  arg.map (arg.snd.pair ((arg.snd.pair ((atom .one).pair (atom .one))).unary .some))
def start (h : ℕ) : Code ℝ (fun a : Seed =>
    Desk.start a.1 a.2.1 a.2.2.1 h a.2.2.2.1 a.2.2.2.2) :=
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.snd.fst.pair
    (((arg.snd.snd.fst.seq (Forest.P.empty h)).pair (atom .empty)).pair
      (arg.snd.snd.snd.snd.seq first))))).seq (store h)

abbrev WaveIn (h : ℕ) (A : Type) := ℕ × ℕ × Mem h × A
def change (h : ℕ) : Code ℝ (fun a : WaveIn h Wiring.Log =>
    Desk.change a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  ((arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.fst.pair arg.snd.snd.snd))).seq
    (Forest.P.changes h)).pair arg.snd.snd.fst.snd
def send (h : ℕ) : Code ℝ (fun a : WaveIn h (ℝ × Cable.Wave) =>
    Desk.send a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  ((arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.fst.pair arg.snd.snd.snd))).seq
    (Forest.P.send h)).pair arg.snd.snd.fst.snd

abbrev Request (A : Type) := ℕ × ℕ × File × A
def solution : Code ℝ (fun a : Request ListE => Desk.solution a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  arg.snd.snd.snd.filter
    (((arg.fst.fst.pair (arg.fst.snd.snd.fst.pair
      ((arg.fst.snd.fst.pair arg.snd).seq Root.P.loc))).seq Trie.P.get).unary .present)

def dummy {A : Type} : Code ℝ (fun _ : A => Desk.dummy) :=
  ((atom .zeroI).pair ((atom .zeroI).pair ((atom .zeroI).pair (atom .zero)))).pair
    ((atom .zero).pair (atom .zero))
def fetch : Code ℝ (fun a : ℕ × File × ℕ => Desk.fetch a.1 a.2.1 a.2.2) :=
  Trie.P.get.binary dummy .getD
def decode : Code ℝ (fun a : ℕ × File × List ℕ => Desk.decode a.1 a.2.1 a.2.2) :=
  arg.snd.snd.map ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq fetch).fst
def report (h : ℕ) : Code ℝ (fun a : ℕ × ℕ × Mem h => Desk.report a.1 a.2.1 a.2.2) :=
  (arg.fst.pair (arg.snd.snd.snd.pair
    ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq (Forest.P.collect h)))).seq decode

abbrev Work (h : ℕ) (A : Type) := ℕ × ℕ × ℕ × ℝ × Mem h × A
def adjust (h : ℕ) : Code ℝ (fun a : Work h Item =>
    Desk.adjust a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  ((arg.snd.fst.pair arg.snd.snd.snd.snd.snd).seq Root.P.loc).extend
    ((let x := arg.fst.snd.snd.snd.snd.fst
      let u := (arg.fst.fst.pair (x.snd.pair arg.snd)).seq fetch
      u.snd.fst.binary ((arg.fst.fst.pair (x.fst.pair arg.snd)).seq (Forest.P.read h)) .plus).extend
      (branch (arg.snd.binary (arg.fst.fst.snd.snd.snd.fst.seq (powW 4)) .le)
        ((arg.fst.fst.snd.snd.snd.snd.snd.pair (arg.snd.pair
          ((arg.fst.fst.snd.snd.fst.pair arg.snd).seq Round.P.coefficient))).unary .some)
        (atom .none)))
def plans (h : ℕ) : Code ℝ (fun a : Work h ListE =>
    updates a.2.2.2.2.2 (Desk.adjust a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1)) :=
  arg.snd.snd.snd.snd.snd.map
    (arg.snd.pair ((arg.fst.fst.pair (arg.fst.snd.fst.pair
      (arg.fst.snd.snd.fst.pair (arg.fst.snd.snd.snd.fst.pair
        (arg.fst.snd.snd.snd.snd.fst.pair arg.snd))))).seq (adjust h)))

def refresh (h : ℕ) : Code ℝ (fun a : ℝ × Work h ListE =>
    Desk.refresh a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2) :=
  (arg.snd.fst.pair (arg.snd.snd.fst.pair (arg.fst.pair
    (arg.snd.snd.snd.snd.snd.fst.pair (arg.snd.seq (plans h)))))).seq (store h)

def color : Code ℝ (fun a : Request Item => Desk.color a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  let e := arg.snd.snd.snd
  let i := (arg.snd.fst.pair e).seq Root.P.loc
  let u := (arg.fst.pair (arg.snd.snd.fst.pair i)).seq fetch
  (arg.snd.fst.pair (e.pair u.snd.snd)).seq Root.P.arc
def select : Code ℝ (fun a : Request ListE => Desk.select a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  solution.map ((arg.fst.fst.pair
    (arg.fst.snd.fst.pair (arg.fst.snd.snd.fst.pair arg.snd))).seq color)
def edits : Code ℝ (fun a : ℕ × ℕ × File × File × ListE =>
    Desk.edits a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  ((arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair arg.snd.snd.snd.snd))).seq select).pair
    ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd)).seq select)

end
end WM.Desk.P
