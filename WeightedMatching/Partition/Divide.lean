import WeightedMatching.Partition.Volume

namespace WM.Partition
open Route.Refine Route.Cut Finset
open Trie (put)
open Route (Verts)
open Layer (Base SetE Arc)
open Save (amount countAt cut)
noncomputable section

abbrev Input := Config × State × Notice
abbrev Pieces := (Labels × Directory) × List ℕ × ℝ × List Arc
def prepare (a : Config) (x : State) (b : Notice) : Pieces :=
  let n := a.1.1
  let l := b.2.2
  ((assign n x.1.1 b.2.1 l,revise n x.1.2 b),select n a.2.1 l,
    Save.sum n a.2.2 l,(Layer.select n a.1.2 l).2)
def keepRow (n : ℕ) (x : State) (i : ℕ) (p : Pieces) : Row :=
  let u := get n x i
  (u.1-p.2.1.length,u.2.1-p.2.2.1,u.2.2+change (n,x.1.1,p.1.1,i) p.2.2.2)
def newRow (n : ℕ) (x : State) (i : ℕ) (p : Pieces) : Row :=
  (p.2.1.length,p.2.2.1,change (n,x.1.1,p.1.1,i) p.2.2.2)
def finish (n : ℕ) (x : State) (b : Notice) (p : Pieces) : State × List ℕ :=
  let y := put n x.2 (b.1,keepRow n x b.1 p)
  ((p.1,put n y (b.2.1,newRow n x b.2.1 p)),p.2.1)
def divide (a : Config) (x : State) (b : Notice) :=
  finish a.1.1 x b (prepare a x b)

variable {B : Base} {n i : ℕ} {H : SetE} {Z : Verts} {r q : Owners} {b : Notice}
  {x : State} {a : Config} {p : Pieces}

structure Ready (B : Base) (n : ℕ) (H : SetE) (Z : Verts) (q : Owners)
    (g : Save.Gains) (b : Notice) (p : Pieces) : Prop where
  labels : LabelsOK n B.X q p.1.1
  index : Index n B.X q p.1.2
  marks : Save.Marked Z b.2.2 p.2.1
  gain : p.2.2.1=amount n g (moved b)
  unique : p.2.2.2.Nodup
  edges : p.2.2.2.toFinset=Layer.touch H (moved b)

theorem prepare_ok (ha : Info B H n Z a) (h : Rep B n H Z r a.2.2 x)
    (hc : Change B.X n r b q) :
    Ready B n H Z q a.2.2 b (prepare a x b) := by
  have ht := ha.index.select hc.distinct hc.subX
  simp only [prepare,ha.bits]
  exact ⟨h.labels.update ha.index.vertices hc,h.index.revise h.fit hc,
    ha.marks.select hc.distinct hc.subX,Save.sum_eq _ _ hc.distinct,ht.2.1,ht.2.2⟩

namespace Ready
variable (ha : Info B H n Z a) (h : Rep B n H Z r a.2.2 x) (hc : Change B.X n r b q)
  (hp : Ready B n H Z q a.2.2 b p)
include ha h hc hp

theorem keep : keepRow n x b.1 p=data B n H Z q a.2.2 b.1 := by
  have hm : p.2.1.length=(Save.carried Z b).card := marked_length hp.marks
  have hu := Save.Split.kept hc ha.sub
  have hg : amount n a.2.2 (fiber B.X q b.1)+amount n a.2.2 (moved b)=
      amount n a.2.2 (fiber B.X r b.1) := by
    rw [hc.remain]; exact sum_sdiff hc.sub
  rw [keepRow,h.rows _ (h.fit _ hc.old),data,data,hm,hp.gain,
    delta_same ha.index.sub hc hp.unique hp.edges h.labels hp.labels]
  simp only [← hu,← hg,Nat.add_sub_cancel,add_sub_cancel_right]
theorem fresh : newRow n x b.2.1 p=data B n H Z q a.2.2 b.2.1 := by
  rw [newRow,data,Save.Split.fresh hc ha.sub,hc.fresh,hp.gain,
    delta_same ha.index.sub hc hp.unique hp.edges h.labels hp.labels,
    cut_out hc.new,zero_add,marked_length hp.marks]; rfl
theorem finish : Rep B n H Z q a.2.2 (Partition.finish n x b p).1 := by
  refine ⟨hp.labels,hp.index,?_,fun i hi => ?_⟩
  · rw [hc.growing]; intro i hi
    exact (mem_insert.mp hi).elim (fun h => h ▸ hc.fit) (h.fit _)
  · simp only [Partition.finish,get,Route.Panel.lookup_put _ _ _ hc.fit hi,
      Route.Panel.lookup_put _ _ _ (h.fit _ hc.old) hi]
    by_cases hj : i=b.2.1
    · subst i; rw [if_pos rfl,hp.fresh ha h hc]
    rw [if_neg hj]
    by_cases he : i=b.1
    · subst i; rw [if_pos rfl,hp.keep ha h hc]
    rw [if_neg he]; change get n x i=_
    rw [h.rows _ hi,data,data,Save.Split.other hc ha.sub he hj,Save.cut,Save.cut,hc.other he hj]
end Ready

theorem divide_ok (ha : Info B H n Z a) (h : Rep B n H Z r a.2.2 x)
    (hc : Change B.X n r b q) :
    Rep B n H Z q a.2.2 (divide a x b).1 ∧ Save.Marked Z b.2.2 (divide a x b).2 := by
  have hp := prepare_ok ha h hc
  rw [divide,ha.bits]
  exact ⟨hp.finish ha h hc,hp.marks⟩
end
end WM.Partition
