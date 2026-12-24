import BinaryNear.Merge

/-! Costed union by size, including all accesses to the radix tree. -/
namespace WM.BinaryNear
open Near Machine Machine.Code
noncomputable section
namespace DSU.P

def cell : Code ℝ (fun x : ℕ × Table × ℕ => DSU.cell x.1 x.2.1 x.2.2) :=
  Trie.P.get.binary (arg.snd.snd.pair (atom .oneI)) .getD

def find : Code ℝ (fun x : ℕ × Table × ℕ => DSU.find x.1 x.2.1 x.2.2) :=
  times arg.fst arg.snd.snd
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq cell).fst

def set : Code ℝ (fun x : ℕ × Table × ℕ × (ℕ × ℕ) => DSU.set x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  (arg.fst.pair (arg.snd.fst.pair
    (arg.snd.snd.fst.pair (arg.snd.snd.snd.unary .some)))).seq Trie.P.write

abbrev Action := ℕ × Table × ℕ × ℕ
def hook : Code ℝ (fun x : Action => DSU.hook x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let u := arg.snd.snd.fst
  let v := arg.snd.snd.snd
  let a := ((arg.fst.pair (arg.snd.fst.pair u)).seq cell).snd
  let b := ((arg.fst.pair (arg.snd.fst.pair v)).seq cell).snd
  let t := (arg.fst.pair (arg.snd.fst.pair (v.pair (u.pair b)))).seq set
  (arg.fst.pair (t.pair (u.pair (u.pair (a.binary b .plusI))))).seq set

def link : Code ℝ (fun x : Action => DSU.link x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let u := arg.snd.snd.fst
  let v := arg.snd.snd.snd
  let a := ((arg.fst.pair (arg.snd.fst.pair u)).seq cell).snd
  let b := ((arg.fst.pair (arg.snd.fst.pair v)).seq cell).snd
  let rev := (arg.fst.pair (arg.snd.fst.pair (v.pair u))).seq hook
  (branch (u.binary v .eqI) arg.snd.fst (branch (b.binary a .leI) hook rev)).castFun
    (by intro x; simp only [decide_eq_true_eq,DSU.link,DSU.mass])

theorem cell_time (n : ℕ) (t : Table) (i : ℕ) : cell.time (n,t,i) ≤ 151*n+66 := by
  have := Trie.P.get_time (W:=ℝ) n i t
  unfold cell; scalar_time; omega

theorem find_time (n : ℕ) (t : Table) (i : ℕ) :
    find.time (n,t,i) ≤ (151*n+120)*n+20 := by
  unfold find
  apply le_trans (times_le _ _ _ _ (151*n+113) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro a
    have := cell_time n t a
    scalar_time; omega

theorem set_time (n : ℕ) (t : Table) (i : ℕ) (a : ℕ × ℕ) :
    set.time (n,t,i,a) ≤ 231*n+114 := by
  have := Trie.P.write_time (W:=ℝ) n i t (some a)
  unfold set; scalar_time; omega

theorem hook_time (n : ℕ) (t : Table) (i j : ℕ) :
    hook.time (n,t,i,j) ≤ 1000*(n+1) := by
  have := cell_time n t i
  have := cell_time n t j
  have := set_time n t j (i,(DSU.cell n t j).2)
  have := set_time n (DSU.set n t j (i,(DSU.cell n t j).2)) i
    (i,(DSU.cell n t i).2+(DSU.cell n t j).2)
  unfold hook; scalar_time; omega

theorem link_time (n : ℕ) (t : Table) (i j : ℕ) :
    link.time (n,t,i,j) ≤ 1500*(n+1) := by
  have := cell_time n t i
  have := cell_time n t j
  have := hook_time n t i j
  have := hook_time n t j i
  unfold link; rw [time_castFun]; scalar_time; split_ifs <;> omega

end DSU.P

open DSU
def joinFee (n : ℕ) := 2*((151*n+120)*n+20) + 1500*(n+1) + 500
def mergeFee (n k : ℕ) := (joinFee n+150)*k + 90

namespace P

def front : Code ℝ BinaryNear.front := arg.snd.fst.seq Direct.P.left
def back : Code ℝ BinaryNear.back := arg.snd.snd.fst.seq Direct.P.right

def first : Code ℝ (fun x : ℕ × Table × EdgeR => BinaryNear.first x.1 x.2.1 x.2.2) :=
  let u := (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.seq front))).seq DSU.P.find
  let v := (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.seq back))).seq DSU.P.find
  (arg.fst.pair (arg.snd.fst.pair (u.pair v))).seq DSU.P.link

def start : Code ℝ (fun x : ℕ × EList => BinaryNear.start x.1 x.2) :=
  arg.snd.scan (atom .empty) ((arg.fst.fst.pair arg.snd).seq first)

abbrev Entry := ℕ × Acc × EdgeR
def afterFind : Code ℝ (fun x : Entry × (ℕ × ℕ) =>
    if x.2.1=x.2.2 then (x.1.2.1.1,x.1.2.1.2.1,x.1.2.2::x.1.2.1.2.2)
    else (DSU.link x.1.1 x.1.2.1.1 x.2.1 x.2.2,x.1.2.2::x.1.2.1.2.1,x.1.2.1.2.2)) :=
  let t := arg.fst.snd.fst.fst
  let r := arg.fst.snd.fst.snd
  let a := t.pair (r.fst.pair (arg.fst.snd.snd.binary r.snd .cons))
  let b := ((arg.fst.fst.pair (t.pair arg.snd)).seq DSU.P.link).pair
    ((arg.fst.snd.snd.binary r.fst .cons).pair r.snd)
  (branch (arg.snd.fst.binary arg.snd.snd .eqI) a b).castFun
    (by intro x; simp only [decide_eq_true_eq])
def appendAt : Code ℝ (fun x : Entry => BinaryNear.appendAt x.1 x.2.1 x.2.2) :=
  let t := arg.snd.fst.fst
  let u := (arg.fst.pair (t.pair (arg.snd.snd.seq front))).seq DSU.P.find
  let v := (arg.fst.pair (t.pair (arg.snd.snd.seq back))).seq DSU.P.find
  (arg.pair (u.pair v)).seq afterFind

def merge : Code ℝ (fun x : ℕ × Split => BinaryNear.merge x.1 x.2) :=
  (arg.snd.snd.scan (((arg.fst.pair arg.snd.fst).seq start).pair
    (arg.snd.fst.pair (atom .nil))) ((arg.fst.fst.pair arg.snd).seq appendAt)).snd

theorem front_time (e : EdgeR) : front.time e ≤ 28 := by
  unfold front Direct.P.left; scalar_time; rw [nat_time]; omega
theorem back_time (e : EdgeR) : back.time e ≤ 35 := by
  unfold back Direct.P.right Direct.P.left; scalar_time; rw [nat_time]; omega

theorem first_time (n : ℕ) (t : Table) (e : EdgeR) :
    first.time (n,t,e) ≤ joinFee n := by
  have := front_time e
  have := back_time e
  have := DSU.P.find_time n t (BinaryNear.front e)
  have := DSU.P.find_time n t (BinaryNear.back e)
  have := DSU.P.link_time n t (DSU.find n t (BinaryNear.front e)) (DSU.find n t (BinaryNear.back e))
  unfold first joinFee; scalar_time; omega

theorem start_time (n : ℕ) (l : EList) :
    start.time (n,l) ≤ (joinFee n+50)*l.length + 10 := by
  unfold start
  apply le_trans (scan_le _ _ _ _ (joinFee n+44) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro e _ t
    have := first_time n t e
    scalar_time; omega

theorem afterFind_time (n : ℕ) (a : Acc) (e : EdgeR) (i j : ℕ) :
    afterFind.time ((n,a,e),i,j) ≤ 1500*(n+1)+160 := by
  have := DSU.P.link_time n a.1 i j
  unfold afterFind; rw [time_castFun]; scalar_time; split <;> omega

theorem appendAt_time (n : ℕ) (a : Acc) (e : EdgeR) :
    appendAt.time (n,a,e) ≤ joinFee n + 100 := by
  have := front_time e
  have := back_time e
  have := DSU.P.find_time n a.1 (BinaryNear.front e)
  have := DSU.P.find_time n a.1 (BinaryNear.back e)
  have := afterFind_time n a e (DSU.find n a.1 (BinaryNear.front e)) (DSU.find n a.1 (BinaryNear.back e))
  unfold appendAt joinFee; scalar_time; omega

theorem merge_time (n : ℕ) (z : Split) :
    merge.time (n,z) ≤ mergeFee n (all z).length := by
  have h₀ := start_time n z.1
  unfold merge mergeFee all
  rw [snd,time_seq,List.length_append]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scan_le _ _ _ _
    (joinFee n+144) ?_) _) _)
  · scalar_time; simp only [Nat.add_mul,Nat.mul_add] at h₀ ⊢; omega
  · intro e _ a
    have := appendAt_time n a e
    scalar_time; omega

end P
end
end WM.BinaryNear
