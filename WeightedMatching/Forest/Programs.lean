import WeightedMatching.Forest.Family

namespace WM.Forest.P
open Machine Machine.Code
open Cable (Tap)
noncomputable section
def span : Code ℝ (fun u : ℕ × ℕ => u.1^u.2) :=
  (times arg.snd (atom .oneI) (arg.snd.binary arg.fst.fst .mulI)).castFun (by
    rintro ⟨b,d⟩
    change (fun k => k*b)^[d] 1 = b^d
    induction d with
    | zero => rfl
    | succ d ih => rw [Function.iterate_succ_apply',ih,pow_succ])

def digit : Code ℝ (fun u : ℕ × ℕ × ℕ => Forest.digit u.1 u.2.1 u.2.2) :=
  (arg.snd.fst.binary ((arg.fst.pair arg.snd.snd).seq span) .divI).extend
    ((arg.snd.binary (arg.fst.fst.binary (arg.snd.binary arg.fst.fst .divI) .mulI) .minusI).castFun
      (g := fun x => x.2%x.1.1) (fun _ => Nat.mod_eq_sub_mul_div.symm))

def connect : Code ℝ (fun u : ℕ × ℕ × Wiring.Write =>
    Cable.port u.2.2.2.2 (Forest.digit u.1 u.2.1 u.2.2.1)) :=
  (((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq digit).pair
    (arg.snd.snd.snd.snd.pair Cable.P.idle)).seq nth

abbrev Request (h : ℕ) (A : Type) := ℕ × ℕ × Item h × Raw × A
def rewire (h : ℕ) : Code ℝ (fun u : Request h Wiring.Write =>
    Forest.rewire u.1 u.2.1 u.2.2.1.1 u.2.2.1.2 u.2.2.2.1 u.2.2.2.2) :=
  let p := arg.snd.snd.snd.snd
  let v := ((arg.snd.fst.pair (arg.snd.snd.fst.fst.pair p)).seq connect).unary .some
  (p.fst.pair (arg.fst.pair (arg.snd.snd.fst.snd.pair
    (p.snd.fst.pair (v.inr.pair arg.snd.snd.snd.fst))))).seq (Wire.P.go (h+1))

def receive (h : ℕ) : Code ℝ (fun u : Request h (ℝ × Tap) =>
    Forest.receive u.1 u.2.1 u.2.2.1.1 u.2.2.1.2 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) :=
  let p := arg.snd.snd.snd.snd.snd
  let v := arg.snd.snd.snd.snd.fst.binary p.snd.snd .times
  branch (((arg.snd.fst.pair p.fst).seq span).binary arg.snd.snd.fst.fst .leI)
    arg.snd.snd.fst.snd
    ((p.fst.pair (arg.fst.pair (arg.snd.snd.fst.snd.pair
      (p.snd.fst.pair (v.inl.pair arg.snd.snd.snd.fst))))).seq (Wire.P.go (h+1)))

def clear (h : ℕ) : Code ℝ (fun u : ℕ × Tree h × ℕ × Raw => Forest.clear u.1 u.2.1 u.2.2.1 u.2.2.2) :=
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair
    ((atom .none).inr.pair arg.snd.snd.snd)))).seq (Wire.P.edit h)

def empty (h : ℕ) : Code ℝ (fun b => Forest.empty b h) :=
  (atom .empty).pair ((powI h).tabulate (arg.snd.pair (Wire.P.blank (h+1))))

abbrev Job (h : ℕ) (A : Type) := ℕ × ℕ × SetUp h × A
def write (h : ℕ) : Code ℝ (fun u : Job h Wiring.Write =>
    Forest.write u.1 u.2.1 u.2.2.1 u.2.2.2) :=
  ((arg.fst.pair (arg.snd.snd.fst.fst.pair arg.snd.snd.snd.snd.fst)).seq Trie.P.get).extend
    (arg.fst.snd.snd.fst.fst.pair
      (arg.fst.snd.snd.fst.snd.map (arg.snd.fst.pair
        ((arg.fst.fst.fst.pair (arg.fst.fst.snd.fst.pair
          (arg.snd.pair (arg.fst.snd.pair arg.fst.fst.snd.snd.snd)))).seq (rewire h)))))

def inject (h : ℕ) : Code ℝ (fun u : Job h (ℝ × Tap) =>
    Forest.inject u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2) :=
  ((arg.fst.pair (arg.snd.snd.fst.fst.pair arg.snd.snd.snd.snd.snd.fst)).seq Trie.P.get).extend
    (arg.fst.snd.snd.fst.fst.pair
      (arg.fst.snd.snd.fst.snd.map (arg.snd.fst.pair
        ((arg.fst.fst.fst.pair (arg.fst.fst.snd.fst.pair
          (arg.snd.pair (arg.fst.snd.pair arg.fst.fst.snd.snd.snd)))).seq (receive h)))))

def reset (h : ℕ) : Code ℝ (fun u : ℕ × SetUp h × ℕ × Raw =>
    Forest.reset u.1 u.2.1 u.2.2.1 u.2.2.2) :=
  ((arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq Trie.P.write).pair
    (arg.snd.fst.snd.map (arg.snd.fst.pair
      ((arg.fst.fst.pair (arg.snd.snd.pair arg.fst.snd.snd)).seq (clear h))))

def read (h : ℕ) : Code ℝ (fun u : ℕ × SetUp h × ℕ => Forest.read u.1 u.2.1 u.2.2) :=
  (arg.snd.fst.snd.map
    ((arg.fst.fst.pair (arg.snd.snd.pair arg.fst.snd.snd)).seq (Wire.P.atNode (h+1))).fst).seq sumW

def peek (h : ℕ) : Code ℝ (fun x : SetUp h => Forest.peek x) :=
  backward arg.snd (atom .none)
    (caseOpt (arg.snd.snd.snd.seq (Wire.P.peek (h+1))) arg.snd.fst (arg.snd.unary .some))
end
end WM.Forest.P
