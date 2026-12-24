import WeightedMatching.Game.Transition

namespace WM.Route.Game.P
open Machine Machine.Code Trie
noncomputable section

def fill : Code ℝ (fun a : (List ℕ × List ℕ) × List ℕ => Game.fill a.1.1 a.1.2 a.2) :=
  ((((arg.fst.fst.len.binary (nat 2) .divI).binary arg.fst.snd.len .minusI).pair arg.snd).seq
    splitAt).extend ((arg.fst.fst.snd.append arg.snd.fst).pair arg.snd.snd)

abbrev Pad := ℕ × List ℕ × List ℕ
def pad : Code ℝ (fun x : Pad => Game.pad x.1 x.2.1 x.2.2) :=
  (arg.snd.pair Trie.P.difference).seq fill

def force : Code ℝ Game.force := arg.fst.append arg.snd.fst

def present : Code ℝ (fun x : (ℕ × List ℕ) × Proposal => Game.present x.1.1 x.1.2 x.2) :=
  caseSum arg.snd
    (((arg.fst.fst.fst.pair (arg.fst.fst.snd.pair arg.snd)).seq pad).pair (atom .none))
    (((arg.fst.fst.fst.pair (arg.fst.fst.snd.pair (arg.snd.seq force))).seq pad).pair
      (arg.snd.unary .some))

def blank {A : Type} : Code ℝ (fun _ : A => Game.blank) := (atom .nil).pair (atom .none)

def follow : Code ℝ (fun x : (ℕ × List ℕ) × Links => Game.follow x.1.1 x.1.2 x.2) :=
  (arg.fst.seq Trie.P.mask).extend
    (arg.fst.snd.filter ((arg.fst.fst.fst.fst.pair (arg.fst.snd.pair arg.snd.fst)).seq Trie.P.member))

def expand : Code ℝ (fun x : (ℕ × List ℕ) × Links => Game.expand x.1.1 x.1.2 x.2) :=
  arg.fst.snd.append (follow.map arg.snd.snd)

def more : Code ℝ (fun x : ℕ × Phase => Game.more x.1 x.2) :=
  ((((nat 2).binary arg.fst .mulI).binary arg.snd.snd.snd .leI).unary .negB).binary
    ((arg.snd.snd.fst.unary .head?).unary .present) .andB

abbrev Revision := (ℕ × ℕ) × Phase × Links
def revise : Code ℝ (fun x : Revision => Game.revise x.1.1 x.1.2 x.2.1 x.2.2) :=
  let j := arg.snd.fst.snd.snd
  branch ((arg.fst.snd.pair arg.snd.fst).seq more)
    (arg.snd.fst.fst.pair ((((arg.fst.fst.pair arg.snd.fst.snd.fst).pair arg.snd.snd).seq expand).pair
      (j.binary j .plusI))) arg.snd.fst

def respond : Code ℝ Game.respond :=
  (arg.snd.snd.append arg.fst.snd.fst).pair
    (caseOpt arg.snd.fst.snd (atom .none)
      (((((arg.fst.fst.fst.fst.fst.pair arg.fst.fst.fst.snd.snd).pair
        (arg.snd.pair arg.fst.snd.snd)).seq revise)).unary .some))

variable {F : Finder}
def consult (p : Code ℝ F) : Code ℝ (fun x : Input =>
    x.2.2.2.elim (F (x.1,x.2.1,x.2.2.1)) (Sum.inr (α := List ℕ))) :=
  caseOpt arg.snd.snd.snd ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq p) arg.snd.inr

def request (p : Code ℝ F) : Code ℝ (Game.request F) :=
  ((arg.fst.fst.fst.pair arg.snd.fst).pair (consult p)).seq present

end
end WM.Route.Game.P
