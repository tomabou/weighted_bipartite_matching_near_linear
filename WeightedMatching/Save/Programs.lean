import WeightedMatching.Save.Push
import WeightedMatching.WalkList

namespace WM.Save
open Route.Refine Machine Machine.Code

noncomputable section
abbrev Params := ℕ × Gains
abbrev Response := Shelf × List ℕ
def touch (n : ℕ) (s : Shelf) (e : Edit) :=
  e.2.elim (fun _ => (entry n s e.1).1) (fun l => l)
def doOne (n : ℕ) (g : Gains) (a : Response) (e : Edit) : Response :=
  (e.2.elim (clear n a.1 e.1) (push n g a.1 e.1),touch n a.1 e++a.2)
def process (n : ℕ) (g : Gains) (s : Shelf) (l : Edits) :=
  l.foldl (doOne n g) (s,[])

namespace P
def tag : Code ℝ (fun a : ℕ × Shelf × ℕ => Save.tag a.1 a.2.1 a.2.2) :=
  (arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq Route.Refine.P.read
def entry : Code ℝ (fun a : ℕ × Shelf × ℕ => Save.entry a.1 a.2.1 a.2.2) :=
  ((arg.fst.pair (arg.snd.fst.snd.pair arg.snd.snd)).seq Trie.P.get).binary
    ((atom .nil).pair ((atom .zero).pair (atom .zero))) .getD
def owner : Code ℝ (fun a : ℕ × ℕ => Save.owner a.1 a.2) :=
  (branch (arg.fst.binary (atom .zeroI) .eqI) arg.snd (arg.fst.binary (atom .oneI) .minusI)).castFun
    (fun _ => by simp [Save.owner])
def sum : Code ℝ (fun a : Params × List ℕ => Save.sum a.1.1 a.1.2 a.2) :=
  (arg.snd.map ((arg.fst.fst.fst.pair (arg.fst.fst.snd.pair arg.snd)).seq Gain.P.price)).seq sumW
abbrev EditIn := ℕ × Shelf × ℕ × ℕ × List ℕ × Book
def write : Code ℝ (fun a : EditIn => Save.write a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  ((arg.fst.pair (arg.snd.fst.fst.pair (arg.snd.snd.snd.fst.pair
    arg.snd.snd.snd.snd.fst))).seq Route.Refine.P.assign).pair
  ((arg.fst.pair (arg.snd.fst.snd.pair (arg.snd.snd.fst.pair arg.snd.snd.snd.snd.snd))).seq Trie.P.store)
def clear : Code ℝ (fun a : ℕ × Shelf × ℕ × ℝ => Save.clear a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  let i := arg.snd.snd.fst
  let w := (arg.fst.pair (arg.snd.fst.pair i)).seq entry
  let z := (atom .nil).pair ((atom .zero).pair arg.snd.snd.snd)
  (arg.fst.pair (arg.snd.fst.pair (i.pair ((atom .zeroI).pair (w.fst.pair z))))).seq write
abbrev PushIn := Params × Shelf × ℕ × List ℕ
def push : Code ℝ (fun a : PushIn => Save.push a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2) :=
  let n := arg.fst.fst
  let i := arg.snd.snd.fst
  let l := arg.snd.snd.snd
  let w := (n.pair (arg.snd.fst.pair i)).seq entry
  let g := ((arg.fst.pair l).seq sum).binary w.snd.fst .plus
  let z := (l.append w.fst).pair (g.pair w.snd.snd)
  (n.pair (arg.snd.fst.pair (i.pair ((i.binary (atom .oneI) .plusI).pair (l.pair z))))).seq write
abbrev One := Params × Response × Edit
def touch : Code ℝ (fun a : One => Save.touch a.1.1 a.2.1.1 a.2.2) :=
  caseSum arg.snd.snd.snd ((arg.fst.fst.fst.pair
    (arg.fst.snd.fst.fst.pair arg.fst.snd.snd.fst)).seq entry).fst arg.snd
def one : Code ℝ (fun a : One => Save.doOne a.1.1 a.1.2 a.2.1 a.2.2) :=
  (caseSum arg.snd.snd.snd ((arg.fst.fst.fst.pair (arg.fst.snd.fst.fst.pair (arg.fst.snd.snd.fst.pair arg.snd))).seq clear)
    ((arg.fst.fst.pair (arg.fst.snd.fst.fst.pair (arg.fst.snd.snd.fst.pair arg.snd))).seq push)).pair (touch.append arg.snd.fst.snd)
def process : Code ℝ (fun a : Params × Shelf × Edits => Save.process a.1.1 a.1.2 a.2.1 a.2.2) :=
  (arg.fst.pair ((arg.snd.fst.pair (atom .nil)).pair arg.snd.snd)).seq one.traverse
end P
end
end WM.Save
