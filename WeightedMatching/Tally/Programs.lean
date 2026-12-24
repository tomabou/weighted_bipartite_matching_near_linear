import WeightedMatching.Tally.Move

namespace WM.Route.Tally.P
open Machine Machine.Code Trie
noncomputable section

def zero {A : Type} : Code ℝ (fun _ : A => Tally.zero) := (atom .zeroI).pair (atom .empty)
def val : Code ℝ (fun y : ℕ × Bag × ℕ => Tally.val y.1 y.2.1 y.2.2) :=
  (((arg.fst.pair (arg.snd.fst.snd.pair arg.snd.snd)).seq Trie.P.get).binary
    ((atom .zeroI).pair (atom .zeroI)) .getD).snd
def entry : Code ℝ (fun y : ℕ × ℕ => Tally.entry y.1 y.2) :=
  branch (arg.snd.binary (atom .zeroI) .eqI) (atom .none) (arg.unary .some)

abbrev Input := ℕ × Bag × ℕ × ℕ
def change : Code ℝ (fun y : Input => Tally.change y.1 y.2.1 y.2.2.1 y.2.2.2) :=
  let old := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq val
  ((arg.snd.fst.fst.binary old .minusI).binary arg.snd.snd.snd .plusI).pair
    ((arg.fst.pair (arg.snd.fst.snd.pair (arg.snd.snd.fst.pair (arg.snd.snd.seq entry)))).seq
      Trie.P.write)

def bump : Code ℝ (fun y : Input => Tally.bump y.1 y.2.1 y.2.2.1 y.2.2.2) :=
  let old := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq val
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair
    (old.binary arg.snd.snd.snd .plusI)))).seq change

def index : Code ℝ Tally.index :=
  ((arg.snd.seq Trie.P.summary).binary ((atom .zeroI).pair (atom .zeroI)) .getD).fst

def dec : Code ℝ (fun y : ℕ × Bag => Tally.dec y.1 y.2) :=
  let i := arg.snd.seq index
  let old := (arg.fst.pair (arg.snd.pair i)).seq val
  (arg.fst.pair (arg.snd.pair (i.pair (old.binary (atom .oneI) .minusI)))).seq change

def step : Code ℝ (fun y : ℕ × Bag × Source => Tally.step y.1 y.2) :=
  ((arg.fst.pair arg.snd.fst).seq dec).pair
    (((arg.snd.fst.seq index).pair (atom .zeroI)).binary arg.snd.snd .cons)
def list : Code ℝ (fun y : ℕ × Bag => Tally.list y.1 y.2) :=
  (times arg.snd.fst (arg.snd.pair (atom .nil)) ((arg.fst.fst.pair arg.snd).seq step)).snd
def keys : Code ℝ (fun y : ℕ × Bag => Tally.keys y.1 y.2) :=
  (arg.fst.pair (list.map arg.snd.fst)).seq (Trie.P.unique arg)
def move : Code ℝ (fun y : ℕ × (Bag × Bag) × ℕ => Tally.move y.1 y.2.1 y.2.2) :=
  let old := (arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq val
  ((arg.fst.pair (arg.snd.fst.fst.pair (arg.snd.snd.pair (atom .zeroI)))).seq change).pair
    ((arg.fst.pair (arg.snd.fst.snd.pair (arg.snd.snd.pair old))).seq change)
def partition : Code ℝ (fun y : ℕ × Bag × List ℕ => Tally.partition y.1 y.2.1 y.2.2) :=
  scan arg.snd.snd (arg.snd.fst.pair zero) ((arg.fst.fst.pair arg.snd).seq move)
def accumulate : Code ℝ (fun y : ℕ × Bag × Source => Tally.accumulate y.1 y.2.1 y.2.2) :=
  backward arg.snd.snd arg.snd.fst
    ((arg.fst.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair (atom .oneI)))).seq bump)

theorem val_time (n : ℕ) (a : Bag) (v : ℕ) : val.time (n,a,v) ≤ 151*n+72 := by
  have := Trie.P.get_time (W := ℝ) n v a.2
  unfold val; scalar_time; omega

theorem entry_time (i d : ℕ) : entry.time (i,d) ≤ 12 := by
  unfold entry; scalar_time; split <;> omega

theorem change_time (n : ℕ) (a : Bag) (i d : ℕ) : change.time (n,a,i,d) ≤ 382*n+220 := by
  have := entry_time i d
  have := val_time n a i
  have := Trie.P.write_time (W := ℝ) n i a.2 (Tally.entry i d)
  unfold change; scalar_time; omega

theorem bump_time (n : ℕ) (a : Bag) (i d : ℕ) : bump.time (n,a,i,d) ≤ 533*n+350 := by
  have := change_time n a i (Tally.val n a i+d)
  have := val_time n a i
  unfold bump; scalar_time; omega

theorem index_time (a : Bag) : index.time a ≤ 27 := by
  have := Trie.P.summary_time (W := ℝ) a.2
  unfold index; scalar_time; omega

theorem dec_time (n : ℕ) (a : Bag) : dec.time (n,a) ≤ 533*n+390 := by
  have := index_time a
  have := val_time n a (Tally.index a)
  have := change_time n a (Tally.index a) (Tally.val n a (Tally.index a)-1)
  unfold dec; scalar_time; omega

theorem step_time (n : ℕ) (a : Bag) (l : Source) : step.time (n,a,l) ≤ 533*n+460 := by
  have := dec_time n a
  have := index_time a
  unfold step; scalar_time; omega

theorem move_time (n : ℕ) (a b : Bag) (i : ℕ) : move.time (n,(a,b),i) ≤ 915*n+600 := by
  have := val_time n a i
  have := change_time n a i 0
  have := change_time n b i (Tally.val n a i)
  unfold move; scalar_time; omega

end
end WM.Route.Tally.P
