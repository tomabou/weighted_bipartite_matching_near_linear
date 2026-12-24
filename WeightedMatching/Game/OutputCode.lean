import WeightedMatching.Game.Output

namespace WM.Route.Game.P
open Trie Machine Machine.Code
noncomputable section

def attempts : Code ℝ Game.attempts :=
  ((nat 1000).binary arg.snd.snd .mulI).binary rounds .mulI

def keep : Code ℝ (fun x : (ℕ × Mask) × Link => Game.keep x.1.1 x.1.2 x.2) :=
  ((arg.fst.fst.pair (arg.fst.snd.pair arg.snd.fst)).seq Trie.P.member).binary
    ((arg.fst.fst.pair (arg.fst.snd.pair arg.snd.snd)).seq Trie.P.member) .andB

def inner : Code ℝ (fun y : (ℕ × List ℕ) × Links => Game.inner y.1.1 y.1.2 y.2) :=
  (arg.fst.seq Trie.P.mask).extend (arg.fst.snd.filter
    (((arg.fst.fst.fst.fst.pair arg.fst.snd).pair arg.snd).seq keep))

abbrev Plan := (Env × ℕ) × List ℕ × Links
def ground : Code ℝ (fun y : Plan => Game.ground y.1.1 y.1.2 y.2.1 y.2.2) :=
  let n := arg.fst.fst.fst.fst
  ((n.pair ((nat 100).pair (arg.fst.fst.seq radius))).pair
    (arg.snd.fst.pair ((((n.pair arg.snd.fst).pair arg.snd.snd).seq inner).seq enum))).pair
      (arg.fst.fst.fst.snd.pair arg.fst.snd)
def place : Code ℝ (fun y : Survey × List ℕ => Game.place y.1.1 y.1.2.1 y.1.2.2 y.2) :=
  ((arg.fst.fst.pair (arg.fst.snd.fst.len.binary (arg.fst.fst.seq attempts) .divI)).pair
    (((arg.fst.fst.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq Trie.P.difference).pair
      arg.fst.snd.snd)).seq ground

def lighter : Code ℝ (fun y : ℕ × List ℕ × List ℕ => Game.lighter y.1 y.2.1 y.2.2) :=
  branch (((nat 2).binary arg.snd.snd.len .mulI).binary arg.snd.fst.len .leI)
    arg.snd.snd Trie.P.difference

def phase : Code ℝ (fun y : (Env × List ℕ) × Certificate => Game.phase y.1.1 y.1.2 y.2) :=
  let n := arg.fst.fst.fst.fst
  ((n.pair (arg.fst.snd.pair arg.snd.fst)).seq Trie.P.difference).pair
    (((n.pair arg.snd.snd).seq (Trie.P.unique arg)).pair (atom .oneI))

abbrev Closing := ((Survey × List ℕ) × Arena) × Verdict

def result : Code ℝ (fun y : Closing =>
    Game.result y.1.1.1.1 y.1.1.1.2.1 y.1.1.2 y.1.2 y.2) :=
  caseSum arg.snd
    ((((arg.fst.fst.fst.fst.fst.pair arg.fst.fst.fst.fst.snd.fst).pair arg.snd).seq phase).inr)
    ((arg.fst.fst.fst.snd.append
      ((arg.fst.fst.fst.fst.fst.fst.fst.pair
        ((arg.fst.fst.snd.seq nodes).pair arg.snd)).seq lighter)).inl)

variable {H : Tester}
def extract (p : Code ℝ H) :
    Code ℝ (fun y : (Survey × List ℕ) × Arena =>
      Game.result y.1.1.1 y.1.1.2.1 y.1.2 y.2 (H (y.1.1.1,y.2))) :=
  ((arg.fst.fst.fst.pair arg.snd).seq p).extend result

def stop : Code ℝ (fun y : Survey × List ℕ => decide (y.1.2.1.length ≤ 4*y.2.length)) :=
  arg.fst.snd.fst.len.binary ((nat 4).binary arg.snd.len .mulI) .leI

def peel (p : Code ℝ H) : Code ℝ (fun y : Survey × List ℕ => Game.peel H y.1 y.2) :=
  branch stop arg.snd.inl (place.extend (extract p))

def sweep (p : Code ℝ H) : Code ℝ (fun y : Survey × Proposal => Game.sweep H y.1 y.2) :=
  caseSum arg.snd ((arg.fst.fst.pair arg.snd).seq (peel p)) arg.snd.inr

def replyTo : Code ℝ (fun y : Survey × Proposal => Game.replyTo y.1.1 y.1.2.1 y.2) :=
  caseSum arg.snd
    (((arg.fst.fst.fst.fst.fst.pair (arg.fst.fst.snd.fst.pair arg.snd)).seq lighter).inl)
    arg.snd.inr

def survey (p : Code ℝ H) : Code ℝ (Game.survey H) :=
  (times (arg.fst.seq attempts) ((atom .nil).inl) (sweep p)).extend replyTo

end
end WM.Route.Game.P
