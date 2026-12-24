import WeightedMatching.Track.Mark
namespace WM.Track
open Route.Refine Finset Machine Machine.Code
open Route (Verts)
open Layer (Base SetE Arc)
open Save (Gains Shelf bill Edits)
open Partition (Config weight)
noncomputable section

structure Context (B : Base) (n : ℕ) (a : Scene) (u : Config) : Prop
    extends Partition.Info B a.H n a.Z u where
  gains : u.2.2=a.g

abbrev Divide := Config × State × Notice
def advise (n : ℕ) (s : Shelf) (b : Notice) (y : Partition.State × List ℕ) : Plan :=
  let i := Partition.get n y.1 b.1
  let j := Partition.get n y.1 b.2.1
  let k := (Save.entry n s b.1).2.2
  ((y.1,Save.divideAt b i.1 j.1 i.2.2 j.2.2 k),b.2.2,[b.1,b.2.1],y.2)
def change (u : Config) (x : State) (b : Notice) :=
  advise u.1.1 x.2 b (Partition.divide u x.1 b)
def split (u : Config) (x : State) (b : Notice) :=
  run u.1.1 u.2.2 x.2 (change u x b)

namespace P
abbrev Ask := (ℕ × Shelf × Notice) × Partition.State × List ℕ
def advise : Code ℝ (fun x : Ask => Track.advise x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  let n := arg.fst.fst
  let b := arg.fst.snd.snd
  let y := arg.snd.fst
  let i := (n.pair (y.pair b.fst)).seq Partition.P.get
  let j := (n.pair (y.pair b.snd.fst)).seq Partition.P.get
  let z := (n.pair (arg.fst.snd.fst.pair b.fst)).seq Save.P.entry
  let w := b.pair (i.fst.pair (j.fst.pair (i.snd.snd.pair (j.snd.snd.pair z.snd.snd))))
  (y.pair (w.seq Save.P.divideAt)).pair (b.snd.snd.pair ((both b.fst b.snd.fst).pair arg.snd.snd))
def change : Code ℝ (fun x : Divide => Track.change x.1 x.2.1 x.2.2) :=
  let i := arg.fst.fst.fst.pair (arg.snd.fst.snd.pair arg.snd.snd)
  let y := (arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq Partition.P.divide
  (i.pair y).seq advise
def split : Code ℝ (fun x : Divide => Track.split x.1 x.2.1 x.2.2) :=
  ((arg.fst.fst.fst.pair arg.fst.snd.snd).pair (arg.snd.fst.snd.pair change)).seq run

theorem advise_time (n : ℕ) (s : Shelf) (b : Notice) (y : Partition.State × List ℕ) :
    advise.time ((n,s,b),y) ≤ 1200*(n+1) := by
  let i := Partition.get n y.1 b.1
  let j := Partition.get n y.1 b.2.1
  have := Partition.P.get_time n y.1 b.1
  have := Partition.P.get_time n y.1 b.2.1
  have := Save.P.entry_time n s b.1
  have := Save.P.divideAt_time (b,i.1,j.1,i.2.2,j.2.2,(Save.entry n s b.1).2.2)
  unfold advise both; scalar_time; unfold i j at *; omega
theorem split_time (u : Config) (x : State) (b : Notice) :
    split.time (u,x,b) ≤ run.time ((u.1.1,u.2.2),x.2,Track.change u x b)+
      Partition.P.divide.time (u,x.1,b)+1400*(u.1.1+1) := by
  have := advise_time u.1.1 x.2 b (Partition.divide u x.1 b)
  unfold split change; scalar_time; omega
end P

variable {B : Base} {n k N v : ℕ} {a : Scene} {p : Place} {x : State} {b : Notice} {r : Owners}
  {u : Config}

theorem static (hc : Change B.X n p.r b r) (i : ℕ)
    (hi : i ∉ Save.dirty (Save.split B a.H a.Z p.r r p.c b))
    (v : ℕ) (hv : v ∈ a.Z) (hx : v ∈ B.X) (he : p.r v=i) : r v=i := by
  by_cases hm : v ∈ moved b
  · have hj : b.2.1 ∈ names a.Z r := mem_names.mpr ⟨_,hv,hc.target hm⟩
    have hu := he.symm.trans (hc.source hm)
    simp [Save.split,hj,Save.renew,Save.dirty,Save.news,Save.reset,hu] at hi
  · exact (hc.keep hx hm).trans he

namespace Valid
variable (h : Valid B k n a p x) (hb : Ruler.Limits B n k N) (hu : Context B n a u)
  (hc : Change B.X n p.r b r)
include h hb hu hc
theorem change : Prepared B k n a p a r 0 0 (Track.change u x b) := by
  have hi := h.rows.fit _ hc.old
  have ht : Partition.Rep B n a.H a.Z p.r u.2.2 x.1 := by rw [hu.gains]; exact h.rows
  obtain ⟨hr,hm⟩ := Partition.divide_ok hu.toInfo ht hc
  rw [hu.gains] at hr
  have he : (Partition.divide u x.1 b).2.length=(Save.carried a.Z b).card :=
    Partition.marked_length hm
  simp only [Track.change,advise,hu.bits,hr.count hi,hr.count hc.fit,hr.cap hi,hr.cap hc.fit,
    h.shelf.cost hi,Save.divide_eq hu.sub hc]
  refine ⟨h.sub,h.marks,Subset.rfl,rfl,hr,?_,Save.onList.valid hc.subX,?_,?_,fun v hv hn => hc.keep hv (mt List.mem_toFinset.mp hn),
    ?_,fun i hi v hv => static hc i hi v hv (h.marks hv),?_,le_rfl,hc.distinct,?_,?_,?_,?_⟩
  · simp only [zero_add,he]; exact Save.split_ok hb h.sub h.cache h.rows.fit h.marks hc
  · intro i hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    exact hv.elim (fun h => h ▸ hi) (fun h => h ▸ hc.fit)
  · apply Save.onList.valid; rw [hm.2]; exact (inter_subset_left ..).trans hc.subX
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    simp only [Partition.data,Save.Split.other hc h.marks hi.1 hi.2,Save.cut,hc.other hi.1 hi.2]
  · intro v hv hn
    apply hc.keep (h.marks hv)
    intro ht
    apply hn; rw [← List.mem_toFinset,hm.2]; exact mem_inter.mpr ⟨ht,hv⟩
  · simp only [he,Save.carried,moved]
    exact (card_le_card (inter_subset_left ..)).trans (List.toFinset_card_le _)
  · simp only [zero_add,Save.bill_eq _ hc.distinct]
    exact Route.Cut.volume_pos (fun v _ => Partition.positive B v) hc.subX hc.nonempty
  · simp only [Save.bill_eq _ hc.distinct]; exact hc.spend _
  · simp only [he,mul_zero,add_zero]; exact Save.Split.spend hc

theorem split : ∃ c, Step B k n a p a ⟨r,c⟩ 0 0 (Track.split u x b) (P.split.time (u,x,b)) := by
  have he : Track.split u x b=run n a.g x.2 (Track.change u x b) := by rw [Track.split,hu.bits,hu.gains]
  rw [he]
  refine ⟨_,(h.change hb hu hc).step h ?_⟩
  have ht := P.split_time u x b
  rw [hu.bits,hu.gains] at ht
  have := Partition.P.divide_time hu.toInfo x.1 hc.subX
  change _ ≤ _ + 20000*(n+1)*(Save.bill (weight B) b.2.2+1)
  ring_nf at this ht ⊢; omega
end Valid
end
end WM.Track
