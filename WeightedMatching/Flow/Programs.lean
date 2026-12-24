import WeightedMatching.Flow.Origin
namespace WM.Flow.P
open Machine Machine.Code
open Node (Data Record)
open Canopy (Stack)
open Save (Gains)
noncomputable section
abbrev Input := (ℕ × ℕ) × Stack × Stack

def applyAll : Code ℝ (fun a : ℕ × Gains × Changes => Flow.applyAll a.1 a.2.1 a.2.2) :=
  Save.P.addGain.traverse
def record : Code ℝ Node.record := (arg.fst.seq Node.P.cap).pair ((arg.fst.seq Node.P.value).pair arg.snd)
def replace : Code ℝ (fun a : ℕ × Record × Record => Flow.replace a.1 a.2.1 a.2.2) :=
  let x := arg.snd.fst.snd.fst
  let y := arg.snd.snd.snd.fst
  let p := arg.fst.pair ((atom .zero).binary x .minus)
  let q := arg.snd.fst.snd.snd.pair x
  let r := arg.fst.pair y
  let s := arg.snd.snd.snd.snd.pair ((atom .zero).binary y .minus)
  p.binary (q.binary (r.binary (s.binary (atom .nil) .cons) .cons) .cons) .cons
def change : Code ℝ (fun a : Input × ℕ =>
    Flow.change a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2) :=
  let x := ((arg.fst.fst.pair arg.fst.snd.fst).pair arg.snd).seq Node.P.inspect
  let y := ((arg.fst.fst.pair arg.fst.snd.snd).pair arg.snd).seq Node.P.inspect
  (arg.snd.pair ((x.seq record).pair (y.seq record))).seq replace
def changes : Code ℝ (fun a : Input × List ℕ =>
    Flow.changes a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2) :=
  arg.snd.flatMap ((arg.fst.fst.pair arg.snd).seq change)
def erase : Code ℝ (fun a : ℕ × Gains × ℕ => Gain.put a.1 a.2.1 a.2.2 0) :=
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.pair (atom .zero)))).seq Gain.P.put
def clear : Code ℝ (fun a : ℕ × Gains × List ℕ => Flow.clear a.1 a.2.1 a.2.2) := erase.traverse
def widen : Code ℝ (fun a : ℕ × Gains × List ℕ => Flow.extend a.1 a.2.1 a.2.2) :=
  let k := (nat 3).binary arg.fst .mulI
  ((arg.fst.seq Atlas.P.next).pair (((k.pair arg.snd.fst).seq Gain.P.pad).pair arg.snd.snd)).seq clear
def origin : Code ℝ (fun a : (ℕ × ℕ) × Gains × List ℕ => Flow.origin a.1.1 a.1.2 a.2.1 a.2.2) :=
  let n := arg.fst.fst
  let g := (n.pair arg.snd).seq widen
  let i := (arg.fst.snd.pair n).seq Atlas.P.root
  let w := ((n.pair arg.snd.fst).pair arg.snd.snd).seq Save.P.sum
  ((n.seq Atlas.P.next).pair (g.pair (i.pair w))).seq Save.P.addGain

theorem applyAll_time (n : ℕ) (g : Gains) (l : Changes) :
    applyAll.time (n,g,l) ≤ 640*(n+1)*l.length+12 := by
  induction l generalizing g with
  | nil => rw [applyAll,traverse_nil]; omega
  | cons a l ih =>
    obtain ⟨i,d⟩ := a
    have := Save.P.addGain_time n g i d
    have := ih (Save.addGain n g i d)
    rw [applyAll,traverse_cons,List.length_cons,Nat.mul_succ]; unfold applyAll at *; simp only; omega
theorem record_time (d : Data) : record.time d ≤ 62 := by
  have := Node.P.cap_time d.1; have := Node.P.value_time d.1
  unfold record; scalar_time; omega
theorem replace_time (u : ℕ) (a b : Record) : replace.time (u,a,b) ≤ 145 := by
  unfold replace; scalar_time; omega
theorem change_time {n h u : ℕ} (x y : Stack) (hu : u ∈ Atlas.grid h n) :
    change.time (((n,h),x,y),u) ≤ 4400*(n+h+1) := by
  have := Node.P.inspect_time n h x u hu; have := Node.P.inspect_time n h y u hu
  have := record_time (Node.inspect n h x u); have := record_time (Node.inspect n h y u)
  have := replace_time u (Node.record (Node.inspect n h x u)) (Node.record (Node.inspect n h y u))
  unfold change; scalar_time; omega
theorem changes_time {n h : ℕ} {l : List ℕ} (x y : Stack)
    (hl : Save.onList (Atlas.grid h n) l) :
    changes.time (((n,h),x,y),l) ≤ 4700*(n+h+1)*l.length+10 := by
  rw [changes]; apply le_trans (flatMap_le _ _ _ (4450*(n+h+1)) 4 ?_)
  · scalar_time; ring_nf; omega
  · intro u hu; have := change_time x y (hl u hu)
    exact ⟨by scalar_time; omega,le_rfl⟩
theorem erase_time (n : ℕ) (g : Gains) (u : ℕ) : erase.time (n,g,u) ≤ 300*(n+1) := by
  have := Gain.P.put_time n g u 0; unfold erase; scalar_time; omega
theorem clear_time (n : ℕ) (g : Gains) (vs : List ℕ) :
    clear.time (n,g,vs) ≤ 320*(n+1)*vs.length+12 := by
  induction vs generalizing g with
  | nil => rw [clear,traverse_nil]; omega
  | cons u vs ih =>
    have := erase_time n g u
    have := ih (Gain.put n g u 0)
    rw [clear,traverse_cons,List.length_cons,Nat.mul_succ]; unfold clear at *; simp only; omega
theorem widen_time (n : ℕ) (g : Gains) (vs : List ℕ) :
    widen.time (n,g,vs) ≤ 1400*(n+1)*(vs.length+1) := by
  have := Gain.P.pad_time (3*n) g
  have := clear_time (Atlas.next n) (Gain.pad (3*n) g) vs
  unfold widen Atlas.P.next; scalar_time; rw [nat_time,nat_time]; unfold Atlas.next at *; ring_nf at *; omega
theorem origin_time (n h : ℕ) (g : Gains) (vs : List ℕ) :
    origin.time ((n,h),g,vs) ≤ 4500*(n+1)*(vs.length+1) := by
  have := widen_time n g vs
  have := Save.P.sum_time n g vs
  have := Atlas.P.root_time h n
  have := Save.P.addGain_time (Atlas.next n) (Flow.extend n g vs) (Atlas.root h n) (Save.sum n g vs)
  unfold origin Atlas.P.next; scalar_time; rw [nat_time]; unfold Atlas.next at *; ring_nf at *; omega
end
end WM.Flow.P
