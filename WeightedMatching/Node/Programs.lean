import WeightedMatching.Node.Inspection
namespace WM.Node
open Machine Machine.Code
open Canopy (Stack)
open Atlas (addr high low)
noncomputable section
abbrev Params := (ℕ × ℕ) × Stack
abbrev Request := Params × ℕ × ℕ
abbrev Look := Params × ℕ

namespace P
def value : Code ℝ Node.value :=
  branch (arg.fst.fst.binary (atom .zeroI) .eqI) (atom .zero)
    (arg.fst.snd.fst.binary arg.snd.fst .plus)
def numerator : Code ℝ Node.numerator := arg.fst.snd.fst.binary value .minus
def denom : Code ℝ Node.denom := arg.fst.snd.snd.binary arg.snd.snd .plus
def cap : Code ℝ Node.cap := arg.snd.snd
def points : Code ℝ (fun a : ℕ × Track.State × ℕ => Node.points a.1 a.2.1 a.2.2) :=
  ((arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq Partition.P.get).pair
    ((arg.fst.pair (arg.snd.fst.snd.pair arg.snd.snd)).seq Save.P.entry).snd
def up : Code ℝ (fun a : Request => Node.up a.1.1.1 a.1.1.2 a.1.2 a.2.1 a.2.2) :=
  let n := arg.fst.fst.fst
  let h := arg.fst.fst.snd
  let i := arg.snd.fst
  let k := i.binary (atom .oneI) .plusI
  let x := arg.fst.snd
  let y := (x.pair i).seq Canopy.P.state
  let z := (x.pair k).seq Canopy.P.state
  let v := (n.pair (y.fst.pair arg.snd.snd)).seq Partition.P.sample
  let j := (n.pair (z.pair v)).seq Track.P.cur
  branch (h.binary k .leI) ((h.pair n).seq Atlas.P.root) ((n.pair (k.pair j)).seq Atlas.P.addr)
def request : Code ℝ (fun a : Request => Node.request a.1.1.1 a.1.1.2 a.1.2 a.2.1 a.2.2) :=
  let n := arg.fst.fst.fst
  let h := arg.fst.fst.snd
  let x := (arg.fst.snd.pair arg.snd.fst).seq Canopy.P.state
  let w := (n.pair (x.pair arg.snd.snd)).seq points
  w.pair (branch (w.fst.fst.binary (atom .zeroI) .eqI) ((h.pair n).seq Atlas.P.root) up)
def inspect : Code ℝ (fun a : Look => Node.inspect a.1.1.1 a.1.1.2 a.1.2 a.2) :=
  let u := arg.fst.fst.fst.pair arg.snd
  (arg.fst.pair ((u.seq Atlas.P.high).pair (u.seq Atlas.P.low))).seq request

theorem value_time (p : Packet) : value.time p ≤ 40 := by unfold value; scalar_time; split <;> omega
theorem numerator_time (p : Packet) : numerator.time p ≤ 55 := by
  have := value_time p; unfold numerator; scalar_time; omega
theorem denom_time (p : Packet) : denom.time p ≤ 25 := by unfold denom; scalar_time; omega
theorem cap_time (p : Packet) : cap.time p ≤ 6 := by unfold cap; scalar_time; omega

theorem points_time (n : ℕ) (x : Track.State) (j : ℕ) : points.time (n,x,j) ≤ 330*(n+1) := by
  have := Partition.P.get_time n x.1 j; have := Save.P.entry_time n x.2 j
  unfold points; scalar_time; omega
theorem up_time (n h : ℕ) (x : Stack) (i j : ℕ) : up.time (((n,h),x),i,j) ≤ 700*(n+i+1) := by
  let y := Canopy.state x i
  let z := Canopy.state x (i+1)
  let v := Partition.sample n y.1 j
  have := Canopy.P.state_time x i
  have := Canopy.P.state_time x (i+1)
  have := Partition.P.sample_time n y.1 j
  have := Track.P.cur_time n z v
  have := Atlas.P.root_time h n
  have := Atlas.P.addr_time n (i+1) (Track.cur n z v)
  unfold up; scalar_time; unfold v y z at *; split <;> omega
theorem request_time (n h : ℕ) (x : Stack) (i j : ℕ) :
    request.time (((n,h),x),i,j) ≤ 1800*(n+i+1) := by
  have := up_time n h x i j
  have := Canopy.P.state_time x i
  have := points_time n (Canopy.state x i) j
  have := Atlas.P.root_time h n
  unfold request; scalar_time; split <;> omega
theorem inspect_time (n h : ℕ) (x : Stack) (u : ℕ) (hu : u ∈ Atlas.grid h n) :
    inspect.time (((n,h),x),u) ≤ 2000*(n+h+1) := by
  have := Atlas.P.high_time n u
  have := Atlas.P.low_time n u
  have := request_time n h x (high n u) (low n u)
  have := Atlas.in_grid.mp hu
  unfold inspect; scalar_time; omega
end P
end
end WM.Node
