import WeightedMatching.Partition.Boundary
namespace WM.Partition.P
open Machine Machine.Code
open Layer (Arc)
open Route.Refine (Labels)
noncomputable section

def one : Code ℝ (fun a : At × ℕ => Partition.one (Route.Refine.read a.1.1 a.1.2.1) a.1.2.2 a.2) :=
  let k := (arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq Route.Refine.P.read
  branch (k.binary arg.fst.snd.snd .eqI) (atom .one) (atom .zero)
def view : Code ℝ (fun a : At × Arc => Partition.view a.1 a.2) :=
  let x := (arg.fst.pair (arg.snd.seq Layer.P.lhs)).seq one
  let y := (arg.fst.pair (arg.snd.seq Layer.P.rhs)).seq one
  arg.snd.snd.binary ((x.binary y .minus).seq absW) .times
def difference : Code ℝ (fun x : Shift × Arc =>
    Partition.view (x.1.1,x.1.2.2) x.2 - Partition.view (x.1.1,x.1.2.1,x.1.2.2.2) x.2) :=
  (((arg.fst.fst.pair arg.fst.snd.snd).pair arg.snd).seq view).binary
    (((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.fst.snd.snd.snd)).pair arg.snd).seq view) .minus
def change : Code ℝ (fun a : Shift × List Arc => Partition.change a.1 a.2) :=
  (arg.snd.map ((arg.fst.fst.pair arg.snd).seq difference)).seq sumW
theorem one_time (a : At) (v : ℕ) : one.time (a,v) ≤ 151*a.1+85 := by
  have := Route.Refine.P.read_time a.1 a.2.1 v
  unfold one; scalar_time; split <;> omega
theorem view_time (a : At) (e : Arc) : view.time (a,e) ≤ 320*(a.1+1) := by
  have := one_time a (Layer.L e)
  have := one_time a (Layer.R e)
  have := absW_time (Partition.one (Route.Refine.read a.1 a.2.1) a.2.2 (Layer.L e)-
    Partition.one (Route.Refine.read a.1 a.2.1) a.2.2 (Layer.R e))
  unfold view Layer.P.lhs Layer.P.rhs; scalar_time
  simp only [Layer.L,Layer.R,src,dst] at *; omega
theorem difference_time (a : Shift) (e : Arc) : difference.time (a,e) ≤ 710*(a.1+1) := by
  have := view_time (a.1,a.2.2) e
  have := view_time (a.1,a.2.1,a.2.2.2) e
  unfold difference; scalar_time; omega
theorem change_time (a : Shift) (l : List Arc) : change.time (a,l) ≤ 820*(a.1+1)*l.length+20 := by
  rw [change,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (map_le _ _ _ (710*(a.1+1)+10) ?_) _) _)
  · have := sumW_time (l.map fun e =>
      Partition.view (a.1,a.2.2) e - Partition.view (a.1,a.2.1,a.2.2.2) e)
    rw [List.length_map] at this; scalar_time; ring_nf at *; omega
  · intro e _; have := difference_time a e; scalar_time; omega

end
end WM.Partition.P
