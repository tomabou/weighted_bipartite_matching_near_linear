import WeightedMatching.Greedy.Large

namespace WM.Route.Greedy.P
open Machine Machine.Code Cut Trie
noncomputable section
abbrev Test := Area × List ℕ × Report
abbrev Marked := Test × Mask

def keep : Code ℝ (fun p : (ℕ × Mask) × Edge => Greedy.keep p.1.1 p.1.2 p.2) :=
  (((arg.fst.fst.pair (arg.fst.snd.pair arg.snd.snd.fst)).seq Trie.P.member).unary .negB).binary
    (((arg.fst.fst.pair (arg.fst.snd.pair arg.snd.snd.snd)).seq Trie.P.member).unary .negB) .andB

def extant : Code ℝ (fun p : (ℕ × Mask) × List Edge => Greedy.extant p.1.1 p.1.2 p.2) :=
  arg.snd.filter ((arg.fst.fst.pair arg.snd).seq keep)

def has : Code ℝ (fun p : (ℕ × Mask) × List ℕ => Greedy.has p.1.1 p.1.2 p.2) :=
  (Trie.P.omitList.unary .head?).unary .present

def alive : Code ℝ (fun p : Marked => Greedy.alive p.1.1.1.1 p.2 p.1.2.2.1) :=
  let n := arg.fst.fst.fst.fst.pair arg.snd
  let r := arg.fst.snd.snd.fst.fst
  ((n.pair r.fst).seq has).binary ((n.pair r.snd).seq has) .andB

def area : Code ℝ (fun a : Marked => Greedy.area a.1.1 a.2 a.1.2.2) :=
  let x := arg.fst.fst
  let p := x.fst.fst.pair arg.snd
  let q := arg.fst.snd.snd.snd
  let d := q.fst.pair ((q.snd.seq Route.P.rows).pair (atom .empty))
  (d.pair (((p.pair x.snd.fst).seq Trie.P.omitList).pair
    ((p.pair x.snd.snd).seq extant))).pair
      (((nat 8).binary x.fst.snd.fst .mulI).pair x.fst.snd.snd)

def select : Code ℝ (fun p : Marked =>
    if Greedy.alive p.1.1.1.1 p.2 p.1.2.2.1 then
      (Scan.both (Greedy.area p.1.1 p.2 p.1.2.2)) ++ p.1.2.1 else p.1.2.1) :=
  branch alive ((area.seq Scan.P.both).append arg.fst.snd.fst) arg.fst.snd.fst

def stop : Code ℝ (fun x : Test => decide (x.1.2.1.length ≤ 4*x.2.1.length)) :=
  arg.fst.snd.fst.len.binary ((nat 4).binary arg.snd.fst.len .mulI) .leI

def step : Code ℝ (fun a : Test => Greedy.step a.1 a.2.1 a.2.2) :=
  branch stop arg.snd.fst
    (((arg.fst.fst.fst.pair arg.snd.fst).seq Trie.P.mask).extend select)

def peel : Code ℝ (fun x : Area × Reports => Greedy.peel x.1 x.2) :=
  scan arg.snd (atom .nil) ((arg.fst.fst.pair arg.snd).seq step)

theorem keep_time (n : ℕ) (t : Mask) (e : Edge) : keep.time ((n,t),e) ≤ 302*n+159 := by
  have := Trie.P.member_time n t e.2.1
  have := Trie.P.member_time n t e.2.2
  unfold keep; scalar_time; omega

theorem extant_time (n : ℕ) (t : Mask) (l : List Edge) :
    extant.time ((n,t),l) ≤ (302*n+219)*l.length+9 := by
  apply le_trans (filter_le _ _ _ (302*n+170) ?_)
  · scalar_time; ring_nf; omega
  · intro e _
    have := keep_time n t e
    scalar_time; omega

theorem has_time (n : ℕ) (t : Mask) (l : List ℕ) :
    has.time ((n,t),l) ≤ (151*n+125)*l.length+13 := by
  have := Trie.P.omit_time n t l
  unfold has; scalar_time; omega

theorem alive_time (x : Area) (u : List ℕ) (q : Report) (t : Mask) :
    alive.time ((x,u,q),t) ≤ (151*x.1.1+125)*(q.1.1.1.length+q.1.1.2.length)+95 := by
  have := has_time x.1.1 t q.1.1.1
  have := has_time x.1.1 t q.1.1.2
  unfold alive; scalar_time; ring_nf at *; omega

theorem area_time (x : Area) (u : List ℕ) (q : Report) (t : Mask) :
    area.time ((x,u,q),t) ≤ 320*(x.1.1+1)*(x.2.1.length+x.2.2.length+1) := by
  have := Trie.P.omit_time x.1.1 t x.2.1
  have := extant_time x.1.1 t x.2.2
  unfold area Route.P.rows
  simp only [arg,fst,snd,binary,time_seq,time_pair,time_atom,WM.Machine.Op.steps,nat_time]
  ring_nf at *; omega

end
end WM.Route.Greedy.P
