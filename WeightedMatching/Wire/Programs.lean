import WeightedMatching.Wire.Signal

/-! Compilation of all forest operations, using address length n and
a fixed height h. Arithmetic on a tag uses two scalar components. -/
namespace WM.Wire.P
open Machine Machine.Code

variable {W : Type} [Field W] [LinearOrder W] [IsStrictOrderedRing W]

def mag : Code W (fun a : W => |a|) :=
  (branch ((atom .zero).binary arg .le) arg ((atom .zero).binary arg .minus)).castFun
    (fun a => by simp only [decide_eq_true_eq]; split
                 · exact (abs_of_nonneg (by assumption)).symm
                 · rw [zero_sub,abs_of_neg (lt_of_not_ge (by assumption))])

def queue : Code W (fun x : ℕ × Layer W × ℕ => Wire.queue x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair (arg.snd.fst.snd.pair arg.snd.snd)).seq Trie.P.get).binary (atom .empty) .getD

def values : Code W (fun x : ℕ × Layer W × ℕ => Wire.values x.1 x.2.1 x.2.2) :=
  queue.seq Trie.P.summary

def readLink : Code W (fun x : ℕ × Layer W × ℕ => Wire.readLink x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq Trie.P.get).binary
    ((atom .zeroI).pair ((atom .one).pair ((atom .zero).pair (atom .zero)))) .getD

def cmp : Code W (@Wire.cmp W _) := arg.snd.snd.binary arg.fst.snd .le

def absorb : Code W (fun x : Link W × Tag W => Wire.absorb x.1 x.2) :=
  (arg.fst.snd.snd.fst.binary (arg.fst.snd.fst.binary arg.snd.fst .times) .plus).pair
    (arg.fst.snd.snd.snd.binary ((arg.fst.snd.fst.seq mag).binary arg.snd.snd .times) .plus)

def convert : Code W (fun x : Link W × Raw W => Wire.convert x.1 x.2) :=
  (caseOpt arg.snd (atom .none)
    ((arg.snd.fst.pair ((arg.snd.snd.binary arg.fst.fst.snd.snd.snd .plus).binary
      (arg.fst.fst.snd.fst.seq mag) (.quotient div_zero))).unary .some)).castFun
      (fun x => by rcases x with ⟨a,_|r⟩ <;> rfl)

def install : Code W (fun x : ℕ × Layer W × ℕ × Link W =>
    Wire.install x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  ((arg.fst.pair (arg.snd.fst.fst.pair
    (arg.snd.snd.fst.pair (arg.snd.snd.snd.unary .some)))).seq Trie.P.write).pair arg.snd.fst.snd

abbrev Update (W : Type) := ℕ × Layer W × ℕ × Raw W

def adjust : Code W (fun x : Update W => Wire.adjust x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq readLink).extend
    (arg.fst.snd.fst.fst.pair ((arg.fst.fst.pair (arg.fst.snd.fst.snd.pair
      (arg.snd.fst.pair (((arg.fst.fst.pair
        (((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.fst)).seq queue).pair
          (arg.fst.snd.snd.fst.pair ((arg.snd.pair arg.fst.snd.snd.snd).seq convert)))).seq
            (Trie.P.set (Trie.P.better cmp))).unary .some)))).seq Trie.P.write))

def blank {A : Type} : (h : ℕ) → Code W (fun _ : A => Wire.blank W h)
  | 0 => atom .empty
  | h+1 => ((atom .empty).pair (atom .empty)).pair (blank h)

def atNode : (h : ℕ) → Code W (fun x : ℕ × Bank W h × ℕ => Wire.atNode x.1 x.2.1 x.2.2)
  | 0 => (atom .zero).pair (atom .zero)
  | h+1 =>
    ((arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq readLink).extend
      ((arg.snd.pair ((arg.fst.fst.pair (arg.fst.snd.fst.snd.pair arg.snd.fst)).seq
        (atNode h))).seq absorb)

def winner : (h : ℕ) → Code W (fun t : Bank W h => Wire.winner t)
  | 0 => Trie.P.summary
  | h+1 => arg.snd.seq (winner h)

def peek (h : ℕ) : Code W (fun t : Bank W h => Wire.peek t) :=
  (caseOpt (winner h) (atom .none)
    (branch ((atom .zero).binary arg.snd.snd .le)
      (arg.snd.fst.unary .some) (atom .none))).castFun (by
        intro t
        unfold Wire.peek
        cases Wire.winner t <;> simp [Option.elim])

abbrev Request (W : Type) (h : ℕ) := ℕ × Bank W h × ℕ × Raw W

def write : (h : ℕ) → Code W (fun x : Request W h => Wire.write x.1 x.2.1 x.2.2.1 x.2.2.2)
  | 0 => Trie.P.set (Trie.P.better cmp)
  | h+1 =>
    (((arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd.fst)).seq readLink).fst.pair
      ((arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq adjust)).extend
      (arg.snd.snd.pair
        ((arg.fst.fst.pair (arg.fst.snd.fst.snd.pair (arg.snd.fst.pair
          ((arg.fst.fst.pair (arg.snd.snd.pair arg.snd.fst)).seq values)))).seq (write h)))

end WM.Wire.P
