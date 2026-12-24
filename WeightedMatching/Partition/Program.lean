import WeightedMatching.Partition.Divide
namespace WM.Partition.P
open Route.Refine Route.Cut Finset Machine Machine.Code
open Trie (put)
open Route (Verts)
open Layer (Base SetE Arc)
noncomputable section
abbrev RecordIn := (ℕ × State × ℕ) × Pieces
def prepare : Code ℝ (fun u : Input => Partition.prepare u.1 u.2.1 u.2.2) :=
  let n := arg.fst.fst.fst
  let l := arg.snd.snd.snd.snd
  let x := arg.snd.fst
  let y := (n.pair (x.fst.fst.pair (arg.snd.snd.snd.fst.pair l))).seq Route.Refine.P.assign
  let t := (n.pair (x.fst.snd.pair arg.snd.snd)).seq Route.Refine.P.revise
  let m := (n.pair (arg.fst.snd.fst.pair l)).seq select
  let g := ((n.pair arg.fst.snd.snd).pair l).seq Save.P.sum
  let h := (n.pair (arg.fst.fst.snd.pair l)).seq Layer.P.select
  (y.pair t).pair (m.pair (g.pair h.snd))
def left : Code ℝ (fun u : RecordIn => keepRow u.1.1 u.1.2.1 u.1.2.2 u.2) :=
  let x := arg.fst.snd.fst
  let d := arg.fst.fst.pair (x.fst.fst.pair (arg.snd.fst.fst.pair arg.fst.snd.snd))
  let c := (d.pair arg.snd.snd.snd.snd).seq change
  let z := arg.fst.seq get
  (z.fst.binary arg.snd.snd.fst.len .minusI).pair ((z.snd.fst.binary arg.snd.snd.snd.fst .minus).pair
    (z.snd.snd.binary c .plus))
def right : Code ℝ (fun u : RecordIn => newRow u.1.1 u.1.2.1 u.1.2.2 u.2) :=
  let x := arg.fst.snd.fst
  let d := arg.fst.fst.pair (x.fst.fst.pair (arg.snd.fst.fst.pair arg.fst.snd.snd))
  let c := (d.pair arg.snd.snd.snd.snd).seq change
  arg.snd.snd.fst.len.pair (arg.snd.snd.snd.fst.pair c)
def finish : Code ℝ (fun u : Input × Pieces => Partition.finish u.1.1.1.1 u.1.2.1 u.1.2.2 u.2) :=
  let n := arg.fst.fst.fst.fst
  let x := arg.fst.snd.fst
  let i := arg.fst.snd.snd.fst
  let j := arg.fst.snd.snd.snd.fst
  let u := ((n.pair (x.pair i)).pair arg.snd).seq left
  let v := ((n.pair (x.pair j)).pair arg.snd).seq right
  let y := (n.pair (x.snd.pair (i.pair u))).seq Trie.P.store
  (arg.snd.fst.pair ((n.pair (y.pair (j.pair v))).seq Trie.P.store)).pair arg.snd.snd.fst
def divide : Code ℝ (fun u : Input => Partition.divide u.1 u.2.1 u.2.2) := prepare.extend finish

variable {B : Base} {n : ℕ} {H : SetE} {Z : Verts} {b : Notice} {a : Config}
theorem prepare_time (h : Info B H n Z a) (x : State) (hw : moved b ⊆ B.X) :
    prepare.time (a,x,b) ≤ 3200*(n+1)*(Save.bill (weight B) b.2.2+1) := by
  have ht := visit h.index hw
  have hu := Nat.mul_le_mul_left (2200*(n+1)) ht.input
  have := ht.time
  have := Route.Refine.P.assign_time n x.1.1 b.2.1 b.2.2
  have := Route.Refine.P.revise_time n x.1.2 b
  have := select_time n a.2.1 b.2.2
  have := Save.P.sum_time n a.2.2 b.2.2
  unfold prepare; scalar_time; rw [h.bits]; ring_nf at *; omega

theorem left_time (n : ℕ) (x : State) (i : ℕ) (p : Pieces) :
    left.time ((n,x,i),p) ≤ 1100*(n+1)*(p.2.1.length+p.2.2.2.length+1) := by
  have := get_time n x i
  have := change_time (n,x.1.1,p.1.1,i) p.2.2.2
  have hh := (arg (Γ:=RecordIn) (W:=ℝ)).snd.snd.fst.len_le ((n,x,i),p)
  unfold left; scalar_time; simp only [arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps] at hh; ring_nf at *; omega
theorem right_time (n : ℕ) (x : State) (i : ℕ) (p : Pieces) :
    right.time ((n,x,i),p) ≤ 900*(n+1)*(p.2.1.length+p.2.2.2.length+1) := by
  have := change_time (n,x.1.1,p.1.1,i) p.2.2.2
  have hh := (arg (Γ:=RecordIn) (W:=ℝ)).snd.snd.fst.len_le ((n,x,i),p)
  unfold right; scalar_time; simp only [arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps] at hh; ring_nf at *; omega
theorem finish_time (a : Config) (x : State) (b : Notice) (p : Pieces) :
    finish.time ((a,x,b),p) ≤ 2800*(a.1.1+1)*(p.2.1.length+p.2.2.2.length+1) := by
  have := left_time a.1.1 x b.1 p
  have := right_time a.1.1 x b.2.1 p
  have := Trie.P.store_time a.1.1 x.2 b.1 (keepRow a.1.1 x b.1 p)
  have := Trie.P.store_time a.1.1 (put a.1.1 x.2 (b.1,keepRow a.1.1 x b.1 p))
    b.2.1 (newRow a.1.1 x b.2.1 p)
  unfold finish; scalar_time; ring_nf at *; omega

theorem divide_time (h : Info B H n Z a) (x : State) (hw : moved b ⊆ B.X) :
    divide.time (a,x,b) ≤ 9000*(n+1)*(Save.bill (weight B) b.2.2+1) := by
  have ht := visit h.index hw
  have hm : (Partition.prepare a x b).2.1.length ≤ Save.bill (weight B) b.2.2 :=
    (List.length_filter_le ..).trans ht.input
  have he : (Partition.prepare a x b).2.2.2.length ≤ Save.bill (weight B) b.2.2 := by
    simp only [Partition.prepare,h.bits]; exact ht.output
  have := prepare_time h x hw
  have hf := finish_time a x b (Partition.prepare a x b)
  rw [h.bits] at hf
  have := Nat.mul_le_mul_left (2800*(n+1)) (Nat.add_le_add hm he)
  unfold divide; scalar_time; ring_nf at *; omega

end
end WM.Partition.P
