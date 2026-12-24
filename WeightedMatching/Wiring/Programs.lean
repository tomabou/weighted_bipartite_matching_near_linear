import WeightedMatching.Wiring.Refresh
namespace WM.Wiring.P
open Machine Machine.Code
open Cable (Params)
open Layer (Arc L R)
open Oracle (Arcs)
noncomputable section

def clear : Code ℝ (fun a : ℕ × Arc => Wiring.clear a.1 a.2) :=
  arg.fst.pair ((arg.snd.fst.fst.seq Cable.P.out).pair (atom .nil))
def copy : Code ℝ (fun a : ℕ × Arc => Wiring.copy a.1 a.2) :=
  let i := arg.snd.fst.fst
  arg.fst.pair ((i.seq Cable.P.out).pair (i.seq Cable.P.copies))
def flush : Code ℝ (fun a : ℕ × List ℕ => Wiring.flush a.1 a.2) :=
  arg.snd.map (arg.fst.fst.pair ((arg.snd.seq Cable.P.out).pair (atom .nil)))
def first : Code ℝ (fun a : ℕ × Params × Arcs => Wiring.first a.1 a.2.1 a.2.2) :=
  let i := arg.snd.fst.fst.seq Cable.P.out
  let u := (arg.fst.snd.fst.pair arg.snd).seq Cable.P.build
  arg.snd.snd.map (arg.fst.fst.pair (i.pair u))
def refresh : Code ℝ (fun a : ℕ × Params × Layer.Index × List ℕ =>
    Wiring.refresh a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  let a := arg.snd.fst
  let l := (a.fst.fst.pair arg.snd.snd).seq Layer.P.select
  (arg.fst.pair (a.pair l.snd)).seq first

theorem clear_time (d : ℕ) (e : Arc) : clear.time (d,e) ≤ 50 := by
  have := Cable.P.out_time e.1.1; unfold clear; scalar_time; omega
theorem copy_time (d : ℕ) (e : Arc) : copy.time (d,e) ≤ 120 := by
  have := Cable.P.out_time e.1.1; have := Cable.P.copies_time e.1.1
  unfold copy; scalar_time; omega
theorem flush_time (d : ℕ) (l : List ℕ) : flush.time (d,l) ≤ 120*l.length+15 := by
  unfold flush; apply le_trans (map_le _ _ _ 50 ?_)
  · scalar_time; omega
  · intro i hi; have := Cable.P.out_time i; scalar_time; omega
theorem first_time (d : ℕ) (a : Params) (l : Arcs) :
    first.time (d,a,l) ≤ 3500*(a.1.1+a.1.2+1)*(a.1.2+1)*l.length+20 := by
  unfold first; apply le_trans (map_le _ _ _ (3400*(a.1.1+a.1.2+1)*(a.1.2+1)) ?_)
  · scalar_time; ring_nf; omega
  · intro e he; have := Cable.P.out_time e.1.1; have := Cable.P.build_time a e
    scalar_time; ring_nf at *; omega

theorem refresh_time {B : Layer.Base} {t : Layer.Index} {n : ℕ} {r : List ℕ}
    {H : Layer.SetE} (hi : Layer.Current B n H t) (hu : r.toFinset ⊆ B.X)
    (d h : ℕ) (x : Canopy.Stack) (p : Delta.Prices) :
    refresh.time (d,((n,h),x,p),t,r) ≤
      4500*(n+h+1)*(h+1)*(Save.bill (Partition.weight B) r+1) := by
  have hb := Partition.visit hi hu
  have ht := hb.time
  have hh := (first_time d ((n,h),x,p) (Layer.select n t r).2).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb.output) _)
  unfold refresh; scalar_time; dsimp only at hh; ring_nf at *; omega
end
end WM.Wiring.P
