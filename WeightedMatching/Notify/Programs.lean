import WeightedMatching.Notify.Count
namespace WM.Notify.P
open Route.Refine Finset Machine Machine.Code
open Layer (Base)
open Canopy (Stack note state)
open Atlas (addr)
noncomputable section
abbrev Input := (ℕ × ℕ) × Stack
abbrev Item := Input × ℕ
def moved : Code ℝ (fun a : Item => Notify.moved a.1.1.1 a.1.2 a.2) :=
  let j := arg.snd.binary (atom .oneI) .plusI
  let ok := (arg.fst.fst.fst.binary j .leI).unary .negB
  (branch ok ((arg.fst.snd.pair j).seq Canopy.P.note).snd.snd (atom .nil)).castFun (by
    intro x; simp [Notify.moved])
def current : Code ℝ (fun a : Item × ℕ => Track.cur a.1.1.1.2 (state a.1.1.2 a.1.2) a.2) :=
  let x := (arg.fst.fst.snd.pair arg.fst.snd).seq Canopy.P.state
  (arg.fst.fst.fst.snd.pair (x.pair arg.snd)).seq Track.P.cur
def upper : Code ℝ (fun a : Item => Notify.upper a.1.1.1 a.1.1.2 a.1.2 a.2) := moved.map current
def row : Code ℝ (fun a : Item => note a.1.2 a.2) := (arg.fst.snd.pair arg.snd).seq Canopy.P.note
def sparse : Code ℝ (fun a : Item => Notify.sparse a.1.1.1 a.1.1.2 a.1.2 a.2) :=
  row.snd.fst.append upper
def dense : Code ℝ (fun a : Item => Notify.dense a.1.1.1 a.1.1.2 a.1.2 a.2) :=
  row.fst.snd.append sparse
def heights : Code ℝ (fun a : Input => List.range a.1.1) := arg.fst.fst.seq range
def leaves : Code ℝ (fun a : Input => Notify.leaves a.1.1 a.2) := heights.flatMap row.fst.fst

variable {f : Item → List ℕ}
def node : Code ℝ (fun a : Item × ℕ => addr a.1.1.1.2 a.1.2 a.2) :=
  (arg.fst.fst.fst.snd.pair (arg.fst.snd.pair arg.snd)).seq Atlas.P.addr
def collect (p : Code ℝ f) : Code ℝ (fun a : Input => Notify.collect a.1.1 a.1.2 fun i => f (a,i)) :=
  heights.flatMap (p.map node)
def groups (p : Code ℝ f) : Code ℝ (fun a : Input => Notify.groups a.1.1 a.1.2 fun i => f (a,i)) :=
  ((arg.fst.snd.seq Atlas.P.next).pair (collect p)).seq (Trie.P.unique arg)
def build : Code ℝ (fun a : Input => Notify.build a.1.1 a.1.2 a.2) :=
  leaves.pair ((groups dense).pair (groups sparse))

theorem moved_time (a : Input) (i : ℕ) : moved.time (a,i) ≤ 15*i+180 := by
  have := Canopy.P.note_time a.2 (i+1)
  rw [moved,time_castFun]; scalar_time; split <;> omega
theorem current_time (a : Input) (i j : ℕ) :
    current.time ((a,i),j) ≤ 151*a.1.2+15*i+250 := by
  have := Canopy.P.state_time a.2 i
  have := Track.P.cur_time a.1.2 (state a.2 i) j
  unfold current; scalar_time; omega
theorem row_time (a : Input) (i : ℕ) : row.time (a,i) ≤ 15*i+120 := by
  have := Canopy.P.note_time a.2 i; unfold row; scalar_time; omega
theorem upper_time (a : Input) (i : ℕ) :
    upper.time (a,i) ≤ 310*(a.1.2+i+1)*(Notify.upper a.1.1 a.1.2 a.2 i).length+15*i+200 := by
  have := moved_time a i
  apply le_trans (map_le _ _ _ (151*a.1.2+15*i+250) (fun j _ => current_time a i j))
  unfold Notify.upper; rw [List.length_map]; ring_nf; omega
theorem sparse_time (a : Input) (i : ℕ) :
    sparse.time (a,i) ≤ 310*(a.1.2+i+1)*(Notify.sparse a.1.1 a.1.2 a.2 i).length+30*i+350 := by
  have := upper_time a i; have := row_time a i
  apply le_trans (append_le ..)
  unfold Notify.sparse; rw [List.length_append]; scalar_time; ring_nf at *; omega
theorem dense_time (a : Input) (i : ℕ) :
    dense.time (a,i) ≤ 310*(a.1.2+i+1)*(Notify.dense a.1.1 a.1.2 a.2 i).length+45*i+500 := by
  have := sparse_time a i; have := row_time a i
  apply le_trans (append_le ..)
  unfold Notify.dense; rw [List.length_append]; scalar_time; ring_nf at *; omega
theorem heights_time (a : Input) : heights.time a ≤ 35*a.1.1+30 := by
  have := range_time (W:=ℝ) a.1.1; unfold heights; scalar_time; omega
theorem node_time (a : Input) (i j : ℕ) : node.time ((a,i),j) ≤ 22*a.1.2+80 := by
  have := Atlas.P.addr_time a.1.2 i j; unfold node; scalar_time; omega
end
end WM.Notify.P
