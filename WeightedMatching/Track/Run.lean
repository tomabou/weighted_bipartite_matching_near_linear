import WeightedMatching.Track.Plan
namespace WM.Track
open Route.Refine Route.Cut Finset Machine Machine.Code
open Route (Verts)
open Layer (Base SetE Arc)
open Save (Gains Shelf bill Edits)
open Partition (weight)
noncomputable section

namespace P
def record : Code ℝ (fun x : Plan × Save.Response => Track.record x.1 x.2) :=
  let z := arg.fst.snd
  let l := arg.fst.fst.snd
  let w := (z.fst.append arg.snd.snd).pair (z.snd.fst.append (l.seq Save.P.ids))
  (arg.fst.fst.fst.pair arg.snd.fst).pair (w.pair ((l.seq Save.P.dirty).pair z.snd.snd))
def run : Code ℝ (fun x : (ℕ × Gains) × Shelf × Plan => Track.run x.1.1 x.1.2 x.2.1 x.2.2) :=
  (arg.snd.snd.pair ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst.snd)).seq Save.P.process)).seq record
def combine : Code ℝ (fun x : Log × Log => Track.combine x.1 x.2) :=
  ((arg.fst.fst.fst.append arg.snd.fst.fst).pair (arg.fst.fst.snd.append arg.snd.fst.snd)).pair
    ((arg.fst.snd.fst.append arg.snd.snd.fst).pair (arg.fst.snd.snd.append arg.snd.snd.snd))

theorem record_time (t : Plan) (u : Save.Response) :
    record.time (t,u) ≤ 40*(t.2.1.length+t.2.2.1.length)+180*t.1.2.length+150 := by
  let x := (t,u)
  let z := (arg (Γ:=Plan × Save.Response) (W:=ℝ)).fst.snd
  have := z.fst.append_le arg.snd.snd x
  have := z.snd.fst.append_le (arg.fst.fst.snd.seq Save.P.ids) x
  have := Save.P.ids_time t.1.2
  have := Save.P.dirty_time t.1.2
  simp only [record,x,z,arg,fst,snd,time_seq,time_pair,time_atom,WM.Machine.Op.steps] at *
  omega

theorem run_time (n : ℕ) (g : Gains) (s : Shelf) (t : Plan) :
    run.time ((n,g),s,t) ≤ Save.P.process.time ((n,g),s,t.1.2)+
      40*(t.2.1.length+t.2.2.1.length)+180*t.1.2.length+200 := by
  have := record_time t (Save.process n g s t.1.2)
  unfold run; scalar_time; omega
theorem combine_time (B : Base) (t u : Log) :
    combine.time (t,u) ≤ 40*size B t+130 := by
  let l := (arg (Γ:=Log × Log) (W:=ℝ)).fst
  have := l.fst.fst.append_le arg.snd.fst.fst (t,u)
  have := l.fst.snd.append_le arg.snd.fst.snd (t,u)
  have := l.snd.fst.append_le arg.snd.snd.fst (t,u)
  have := l.snd.snd.append_le arg.snd.snd.snd (t,u)
  have := Save.bill_length (Partition.positive B) t.1.1
  simp only [combine,l,arg,fst,snd,time_seq,time_pair,time_atom,WM.Machine.Op.steps,size,small,localSize] at *
  omega
end P

variable {B : Base} {n k i v z u time : ℕ} {a d : Scene} {p q : Place} {x : State} {r : Owners}
  {t : Plan}

theorem arithmetic {n b c f g t z : ℕ} (hf : g+c+6*b ≤ f) (hr : 1 ≤ z+b)
    (ht : t ≤ 40000*(n+1)*(b+1)+4000*(n+1)*c) :
    t+rate n*g ≤ rate n*f+rate n*z := by
  have := Nat.mul_le_mul_left (rate n) hf
  have := Nat.mul_le_mul_left (40000*(n+1)) hr
  unfold rate at *; ring_nf at *; omega

theorem Prepared.step (h : Prepared B k n a p d r z u t) (hx : Valid B k n a p x)
    (ht : time ≤ P.run.time ((n,a.g),x.2,t)+20000*(n+1)*(Save.bill (weight B) t.2.1+1)) :
    Step B k n a p d (next p r t) z u (run n a.g x.2 t) time := by
  let j := Save.process n a.g x.2 t.1.2
  obtain ⟨hj,hc⟩ := Save.process_spec hx.shelf h.advice.legal
  refine ⟨h.valid hj,h.frame hx hj,?_,h.child j⟩
  apply arithmetic (h.cash hj) h.room
  have hl := h.advice.length
  have := h.count
  have hy := h.length_bound (j:=j)
  have hs := P.run_time n a.g x.2 t
  have := Save.bill_length (Partition.positive B) t.2.1
  have := Nat.mul_le_mul_left (1800*(n+1)) (Nat.add_le_add (Save.bill_length
    (Partition.positive B) j.2) hl)
  simp only [run,j] at hy this ⊢
  ring_nf at ht hc this ⊢; omega
end
end WM.Track
