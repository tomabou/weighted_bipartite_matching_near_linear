import WeightedMatching.Root.Gain
import WeightedMatching.Root.Pulse
namespace WM.Root.P
open Machine Machine.Code
open Oracle (Arcs)
open Layer (Arc)
noncomputable section

def address : Code ℝ (fun x : ℕ × Item => WM.address x.1 x.2) :=
  (arg.snd.snd.fst.binary arg.fst .mulI).binary arg.snd.snd.snd.fst .plusI
def loc : Code ℝ (fun x : ℕ × Item => Root.loc x.1 x.2) := address.seq Cable.P.out
def arc : Code ℝ (fun x : ℕ × Item × ℝ => Root.arc x.1 x.2.1 x.2.2) :=
  let e := arg.snd.fst
  (((arg.fst.pair e).seq address).pair ((e.snd.fst.seq Direct.P.left).pair
    ((e.snd.snd.fst.seq Direct.P.right).pair e.snd.snd.snd))).pair arg.snd.snd

def graph : Code ℝ (fun x : ℕ × ListE => Root.graph x.1 x.2) :=
  arg.snd.map ((arg.fst.fst.pair (arg.snd.pair (atom .one))).seq arc)

def both : Code ℝ (fun x : ℝ × Arc => Root.both x.1 x.2) :=
  let a := arg.fst.binary arg.snd.snd .times
  (arg.snd.fst.snd.fst.pair a).binary
    ((arg.snd.fst.snd.snd.fst.pair ((atom .zero).binary a .minus)).binary (atom .nil) .cons) .cons

def shifts : Code ℝ (fun x : ℝ × Arcs => Root.shifts x.1 x.2) :=
  arg.snd.flatMap ((arg.fst.fst.pair arg.snd).seq both)
def balance : Code ℝ Root.balance :=
  (((atom .one).pair arg.fst).seq shifts).append
    ((((atom .zero).binary (atom .one) .minus).pair arg.snd).seq shifts)
def initial : Code ℝ (fun x : ℕ × ℕ × ListE × Arcs =>
    Root.initial x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  (arg.fst.pair ((atom .empty).pair
    ((((arg.snd.fst.pair arg.snd.snd.fst).seq graph).pair arg.snd.snd.snd).seq balance))).seq
    Flow.P.applyAll

theorem loc_time (r : ℕ) (e : Item) : loc.time (r,e) ≤ 60 := by
  unfold loc address Cable.P.out; scalar_time; rw [nat_time]; omega
theorem arc_time (r : ℕ) (e : Item) (a : ℝ) : arc.time (r,e,a) ≤ 125 := by
  unfold arc address Direct.P.right Direct.P.left; scalar_time; simp only [nat_time]; omega
theorem graph_time (r : ℕ) (l : ListE) : graph.time (r,l)≤185*l.length+10 := by
  apply le_trans (map_le _ _ _ 142 ?_)
  · scalar_time; omega
  · intro e _; have := arc_time r e 1; scalar_time; omega
theorem both_time (a : ℝ) (e : Arc) : both.time (a,e)≤70 := by unfold both; scalar_time; omega
theorem shifts_time (a : ℝ) (l : Arcs) : shifts.time (a,l)≤220*l.length+12 := by
  apply le_trans (flatMap_le _ _ _ 85 2 ?_)
  · scalar_time; omega
  · intro e _; have := both_time a e; exact ⟨by scalar_time; omega,le_rfl⟩
theorem balance_time (p : Delta.Edits) : balance.time p≤300*Delta.cost p+60 := by
  have := shifts_time 1 p.1; have := shifts_time (0-1) p.2
  apply le_trans (append_le _ _ _)
  scalar_time; rw [shifts_length,Delta.cost]; omega
theorem initial_time (n r : ℕ) (P : ListE) (l : Arcs) :
    initial.time (n,r,P,l) ≤ 2000*(n+1)*(P.length+l.length+1) := by
  have := graph_time r P
  have := balance_time (Root.graph r P,l)
  have := Flow.P.applyAll_time n .empty (Root.balance (Root.graph r P,l))
  unfold initial; scalar_time
  simp only [balance_length,Delta.cost,Root.graph,List.length_map] at *
  ring_nf at *; omega
end
end WM.Root.P
