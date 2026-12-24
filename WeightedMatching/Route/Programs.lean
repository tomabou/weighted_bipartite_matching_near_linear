import WeightedMatching.Route.CellCost

namespace WM.Route.P
open Machine Machine.Code Trie
noncomputable section

abbrev Running := Settings × State
abbrev At := Running × ℕ
abbrev WithToken := Running × Token
abbrev Selected := At × Dart
abbrev Delivery := (WithToken × ℕ) × ℕ

abbrev rows : Code ℝ Route.rows := arg.fst.fst
abbrev flow : Code ℝ Route.flow := arg.fst.snd.fst
abbrev room : Code ℝ Route.room := arg.fst.snd.snd
abbrev sent : Code ℝ Route.sent := arg.snd.fst.fst
abbrev lost : Code ℝ Route.lost := arg.snd.fst.snd.fst
abbrev journal : Code ℝ Route.journal := arg.snd.fst.snd.snd
abbrev todo : Code ℝ Route.todo := arg.snd.snd.fst
abbrev stack : Code ℝ Route.stack := arg.snd.snd.snd

def init : Code ℝ (fun a : Input => Route.init a.2.2.1 a.2.2.2) :=
  ((atom .empty).pair ((atom .empty).pair arg.snd.snd.snd)).pair
    (((atom .nil).pair ((atom .nil).pair (atom .nil))).pair (arg.snd.snd.fst.pair (atom .nil)))

def whereAt : Code ℝ (fun a : WithToken => Route.active a.2.1 (Route.stack a.1.2)) :=
  (arg.snd.fst.pair (arg.fst.snd.seq stack)).seq active

def useSlot : Code ℝ (fun x : At => put (bits x.1.1) (Route.room x.1.2)
    (x.2,(Route.slots x.1.1 (Route.room x.1.2) x.2).tail)) :=
  (arg.fst.fst.pair ((arg.fst.snd.seq room).pair
    (arg.snd.pair (((arg.fst.fst.pair ((arg.fst.snd.seq room).pair arg.snd)).seq slots).unary .tail)))).seq write

def applyFlow : Code ℝ (fun x : Running => Route.pour x.1 (Route.flow x.2) (Route.stack x.2)) :=
  (arg.fst.pair ((arg.snd.seq flow).pair (arg.snd.seq stack))).seq pour

def success : Code ℝ (fun x : Delivery =>
    Route.success x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2) :=
  let s : Code ℝ (fun x : Delivery => x.1.1.1.2) := arg.fst.fst.fst.snd
  ((s.seq rows).pair ((arg.fst.fst.fst.seq applyFlow).pair
    ((arg.fst.fst.fst.pair arg.fst.snd).seq useSlot))).pair
      ((((arg.fst.fst.snd.pair ((arg.fst.snd.pair arg.snd).pair (s.seq stack))).binary
        (s.seq sent) .cons).pair (s.seq arg.snd.fst.snd)).pair
          (((s.seq todo).unary .tail).pair (atom .nil)))

def fail : Code ℝ (fun a : WithToken => Route.fail a.1.2 a.2) :=
  let s : Code ℝ (fun a : WithToken => a.1.2) := arg.fst.snd
  s.fst.pair (((s.seq sent).pair
    ((arg.snd.binary (s.seq lost) .cons).pair (s.seq journal))).pair
      (((s.seq todo).unary .tail).pair (atom .nil)))

def climb : Code ℝ (fun a : At => Route.climb a.1.1 a.1.2 a.2) :=
  let s : Code ℝ (fun a : At => a.1.2) := arg.fst.snd
  (((arg.fst.fst.pair ((s.seq rows).pair arg.snd)).seq raise).pair s.fst.snd).pair
    (((s.seq sent).pair ((s.seq lost).pair (arg.snd.binary (s.seq journal) .cons))).pair
      ((s.seq todo).pair ((s.seq stack).unary .tail)))

def discard : Code ℝ (fun a : At => Route.discard a.1.1 a.1.2 a.2) :=
  (((arg.fst.fst.pair ((arg.fst.snd.seq rows).pair arg.snd)).seq skip).pair
    arg.fst.snd.fst.snd).pair arg.fst.snd.snd

def push : Code ℝ (fun x : Selected => Route.push x.1.1.2 x.2) :=
  let s : Code ℝ (fun x : Selected => x.1.1.2) := arg.fst.fst.snd
  s.fst.pair (s.snd.fst.pair ((s.seq todo).pair (arg.snd.binary (s.seq stack) .cons)))

def heightAt : Code ℝ (fun a : At => Route.ht a.1.1 (Route.rows a.1.2) a.2) :=
  (arg.fst.fst.pair ((arg.fst.snd.seq rows).pair arg.snd)).seq ht

def enter : Code ℝ (fun a : Selected =>
    Route.enter a.1.1.1 (Route.rows a.1.1.2) (Route.flow a.1.1.2) a.1.2 a.2) :=
  (((arg.fst.fst.fst.pair arg.snd).seq live).binary
    ((arg.fst.fst.fst.pair ((arg.fst.fst.snd.seq flow).pair arg.snd)).seq avail) .andB).binary
      (((arg.fst.seq heightAt).binary
        ((arg.fst.fst.pair (arg.snd.seq head)).seq heightAt) .leI).unary .negB) .andB

def examine : Code ℝ (fun a : At => Route.examine a.1.1 a.1.2 a.2) :=
  caseOpt ((((arg.fst.fst.pair ((arg.fst.snd.seq rows).pair arg.snd)).seq cell).snd).unary .head?)
    climb (branch enter push (arg.fst.seq discard))

def guard : Code ℝ (fun x : WithToken =>
    decide (height x.1.1+1 ≤ Route.ht x.1.1 (Route.rows x.1.2) x.2.1)) :=
  (arg.fst.fst.fst.snd.fst.binary (atom .oneI) .plusI).binary
    ((arg.fst.pair arg.snd.fst).seq heightAt) .leI

def proceed : Code ℝ (fun x : WithToken × ℕ =>
    (Route.slots x.1.1.1 (Route.room x.1.1.2) x.2).head?.elim
      (Route.examine x.1.1.1 x.1.1.2 x.2)
      (Route.success x.1.1.1 x.1.1.2 x.1.2 x.2)) :=
  caseOpt (((arg.fst.fst.fst.pair ((arg.fst.fst.snd.seq room).pair arg.snd)).seq slots).unary .head?)
    ((arg.fst.fst.pair arg.snd).seq examine) success

def go : Code ℝ (fun x : WithToken => Route.go x.1.1 x.1.2 x.2) :=
  branch guard fail (whereAt.extend proceed)

def step : Code ℝ (fun x : Running => Route.step x.1 x.2) :=
  caseOpt ((arg.snd.seq todo).unary .head?) arg.snd.inr go.inl

def fuel : Code ℝ (fun x : Input => Route.fuel (height x.1) x.2.1 x.2.2.1.length) :=
  arg.snd.snd.fst.len.extend
    (let h := arg.fst.fst.fst.snd.fst.binary (nat 2) .plusI
     let q := arg.fst.snd.fst.binary ((nat 2).binary arg.snd .mulI) .plusI
     (((nat 2).binary (h.binary q .mulI) .mulI).binary
        (h.binary arg.snd .mulI) .plusI).binary (atom .oneI) .plusI)

def solve : Code ℝ Route.solve :=
  caseSum (loop fuel init ((arg.fst.fst.pair arg.snd).seq step)) arg.snd arg.snd

end
end WM.Route.P
