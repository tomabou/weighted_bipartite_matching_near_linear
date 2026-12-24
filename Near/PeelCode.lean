import Near.Rows
import Mathlib.Tactic.Ring

namespace WM.Near.Peel
open Machine Machine.Code
noncomputable section

abbrev Bags := Trie.Bags EdgeR
abbrev Start := (ℕ × Bags) × EList
abbrev State := Rows × List Ends

def tick (n : ℕ) (b : Bags) (s : State) : State :=
  (Trie.summary s.1.2).elim s fun p =>
    (clearCol n s.1 (Trie.bucket n b p.2),p::s.2)

def passes (i : Start) :=
  (i.2.foldl (fun s _ => tick i.1.1 i.1.2 s) (load i.1.1 i.2,[])).2

def solve (n : ℕ) (l : EList) := passes ((n,Trie.group n dst l),l)

namespace P

def flag : Code ℝ (fun x : ℕ × Ends => Peel.flag x.1 x.2) :=
  branch (arg.snd.fst.binary (atom .oneI) .eqI)
    ((arg.fst.pair arg.snd.snd).unary .some) (atom .none)

def read : Code ℝ (fun x : ℕ × Rows × ℕ => Peel.read x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq Trie.P.get).binary
    ((atom .zeroI).pair (atom .zeroI)) .getD

def write : Code ℝ (fun x : ℕ × Rows × ℕ × Ends =>
    Peel.write x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  ((arg.fst.pair (arg.snd.fst.fst.pair
    (arg.snd.snd.fst.pair (arg.snd.snd.snd.unary .some)))).seq Trie.P.write).pair
    ((arg.fst.pair (arg.snd.fst.snd.pair
      (arg.snd.snd.fst.pair (arg.snd.snd.seq flag)))).seq Trie.P.write)

def change (add : Bool) : Code ℝ (fun x : Ends × ℕ => Peel.change add x.1 x.2) :=
  branch (atom (.flag add))
    ((arg.fst.fst.binary (atom .oneI) .plusI).pair (arg.fst.snd.binary arg.snd .plusI))
    ((arg.fst.fst.binary (atom .oneI) .minusI).pair (arg.fst.snd.binary arg.snd .minusI))

def edit (add : Bool) : Code ℝ (fun x : ℕ × Rows × EdgeR => Peel.edit add x.1 x.2.1 x.2.2) :=
  let u := arg.snd.snd.snd.fst
  let v := arg.snd.snd.snd.snd.fst
  let key := arg.fst.pair (arg.snd.fst.pair u)
  (arg.fst.pair (arg.snd.fst.pair (u.pair (((key.seq read).pair v).seq (change add))))).seq write

def load : Code ℝ (fun x : ℕ × EList => Peel.load x.1 x.2) :=
  backward arg.snd ((atom .empty).pair (atom .empty))
    ((arg.fst.fst.pair arg.snd).seq (edit true))

def clearCol : Code ℝ (fun x : ℕ × Rows × EList => Peel.clearCol x.1 x.2.1 x.2.2) :=
  scan arg.snd.snd arg.snd.fst ((arg.fst.fst.pair arg.snd).seq (edit false))

def tick : Code ℝ (fun x : (ℕ × Bags) × State => Peel.tick x.1.1 x.1.2 x.2) :=
  caseOpt (arg.snd.fst.snd.seq Trie.P.summary) arg.snd
    (((arg.fst.fst.fst.pair (arg.fst.snd.fst.pair
      ((arg.fst.fst.fst.pair (arg.fst.fst.snd.pair arg.snd.snd)).seq Trie.P.bucket))).seq clearCol).pair
     (arg.snd.binary arg.fst.snd.snd .cons))

def body : Code ℝ (fun x : Start × State × EdgeR => Peel.tick x.1.1.1 x.1.1.2 x.2.1) :=
  (arg.fst.fst.pair arg.snd.fst).seq tick

def passes : Code ℝ Peel.passes :=
  (scan arg.snd (((arg.fst.fst.pair arg.snd).seq load).pair (atom .nil)) body).snd

def bags : Code ℝ (fun x : ℕ × EList => Trie.group x.1 dst x.2) :=
  Trie.P.group arg.snd.snd.fst

def solve : Code ℝ (fun x : ℕ × EList => Peel.solve x.1 x.2) :=
  ((arg.fst.pair bags).pair arg.snd).seq passes

theorem flag_time (x : ℕ × Ends) : flag.time x ≤ 26 := by
  unfold flag; scalar_time; split <;> omega

theorem read_time (n : ℕ) (r : Rows) (u : ℕ) : read.time (n,r,u) ≤ 151*n+80 := by
  have := Trie.P.get_time (W:=ℝ) n u r.1
  unfold read; scalar_time; omega

theorem write_time (n : ℕ) (r : Rows) (u : ℕ) (a : Ends) :
    write.time (n,r,u,a) ≤ 462*n+280 := by
  have := Trie.P.write_time (W:=ℝ) n u r.1 (some a)
  have := Trie.P.write_time (W:=ℝ) n u r.2 (Peel.flag u a)
  have := flag_time (u,a)
  unfold write; scalar_time; omega

theorem change_time (add : Bool) (a : Ends) (v : ℕ) : (change add).time (a,v) ≤ 40 := by
  unfold change; scalar_time; split <;> omega

theorem edit_time (add : Bool) (n : ℕ) (r : Rows) (e : EdgeR) :
    (edit add).time (n,r,e) ≤ 613*n+520 := by
  have := read_time n r (src e)
  have := write_time n r (src e) (Peel.change add (Peel.read n r (src e)) (dst e))
  have := change_time add (Peel.read n r (src e)) (dst e)
  unfold edit; scalar_time; simp only [src,dst] at *; omega

theorem load_time (n : ℕ) (l : EList) :
    load.time (n,l) ≤ (613*n+580)*l.length+15 := by
  unfold load
  apply le_trans (backward_le _ _ _ _ (613*n+550) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro e _ r
    have := edit_time true n r e
    scalar_time; omega

theorem clear_time (n : ℕ) (r : Rows) (l : EList) :
    clearCol.time (n,r,l) ≤ (613*n+560)*l.length+16 := by
  unfold clearCol
  apply le_trans (scan_le _ _ _ _ (613*n+550) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro e _ s
    have := edit_time false n s e
    scalar_time; omega

theorem body_idle (i : Start) (s : State) (e : EdgeR) (h : Trie.summary s.1.2 = none) :
    (body.run (i,s,e)).time ≤ 50 := by
  have := Trie.P.summary_time (W:=ℝ) s.1.2
  change body.time (i,s,e) ≤ _
  unfold body tick; scalar_time; rw [h]; simp only [Option.elim]; omega

theorem body_active (i : Start) (s : State) (e : EdgeR) {p : Ends}
    (h : Trie.summary s.1.2 = some p) :
    (body.run (i,s,e)).time ≤
      700*(i.1.1+1)*(Trie.bucket i.1.1 i.1.2 p.2).length + 400*(i.1.1+1) := by
  have := Trie.P.summary_time (W:=ℝ) s.1.2
  have := Trie.P.bucket_time i.1.1 i.1.2 p.2
  have := clear_time i.1.1 s.1 (Trie.bucket i.1.1 i.1.2 p.2)
  change body.time (i,s,e) ≤ _
  unfold body tick; scalar_time; rw [h]; simp only [Option.elim]
  ring_nf at *; omega

theorem bags_time (n : ℕ) (l : EList) :
    bags.time (n,l) ≤ (382*n+220)*l.length+9 := by
  unfold bags
  exact Trie.P.group_time _ (c:=10) (by intros; scalar_time; omega) n l

theorem passes_time (i : Start) :
    passes.time i ≤ load.time (i.1.1,i.2) +
      (runScan (fun s a => body.run (i,s,a)) i.2 (Peel.load i.1.1 i.2,[])).time + 25 := by
  unfold passes
  simp only [time,Code.run,Code.value,Op.eval_eq,Op.steps]
  generalize (runScan _ _ _).time = units
  omega
end P
end
end WM.Near.Peel
