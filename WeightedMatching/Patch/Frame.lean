import WeightedMatching.Patch.Link
namespace WM.Route.Patch
open Cut Block Finset Refine Machine Machine.Code
noncomputable section

abbrev NewPoint := ℕ × ℕ × ℕ × ℕ
abbrev Batch := Option NewPoint × List Edge × List Edge
def need (a : Setup) (z : World) (V : Verts) : Mass :=
  fun v => z.pad v+(1+a.θ)*Shard.external z.J V v
def credit (D : Option NewPoint) := D.elim 0 (fun b => 1+b.2.2.2)
def increase (r : Batch) := credit r.1 + 2*r.2.2.length
def work (r : Batch) := r.2.1.length + increase r + 1
def tally (n : ℕ) (b : Tally.Bag) (u : NewPoint) :=
  Tally.change n (Tally.change n b u.1 (Tally.val n b u.1-u.2.2.1)) u.2.1 u.2.2.1
def create (n : ℕ) (x : Packet) (u : NewPoint) : Packet :=
  (Panel.grow (Panel.spawn x.1 u.2.1) u.2.1 u.2.2.2,tally n x.2 u)
def prepare (n : ℕ) (x : Packet) (u : Option NewPoint) :=
  u.elim x (create n x)

inductive Extension (a : Setup) (z : World) (V : Verts) (z' : World) (U : Verts) :
    Option NewPoint → Prop
  | same (he : U=V) (hm : ∀ i ∈ V, z'.A i=z.A i) : Extension a z V z' U none
  | more {u : NewPoint} (old : u.1 ∈ V) (fresh : u.2.1 ∉ V) (fit : u.2.1 < 2^a.n)
      (he : U=insert u.2.1 V) (hm : z'.A u.1+u.2.2.1=z.A u.1) (hn : z'.A u.2.1=u.2.2.1)
      (ha : ∀ i ∈ V, i ≠ u.1 → z'.A i=z.A i)
      (bonus : need a z' U u.2.1 ≤ 1+u.2.2.2) : Extension a z V z' U (some u)

structure Plan (a : Setup) (z : World) (V : Verts) (z' : World) (U : Verts) (r : Batch) : Prop where
  expansion : Extension a z V z' U r.1
  old : ∀ v ∈ V, need a z' U v ≤ need a z V v
  drop : r.2.1.Nodup
  add : r.2.2.Nodup
  was : r.2.1.toFinset ⊆ induced z.J V
  now : (induced z.J V \ r.2.1.toFinset) ∪ r.2.2.toFinset = induced z'.J U
  disjoint : Disjoint (induced z.J V \ r.2.1.toFinset) r.2.2.toFinset
  fit : Journal.Fit a.n (induced z'.J U)

variable {a : Setup} {z z' : World} {V U : Verts} {u : NewPoint} {x : Packet}
  {m : Mass} {r : Batch} {b : Tally.Bag}

theorem need_eq (a : Setup) (z : World) (V : Verts) (v : ℕ) :
    need a z V v + degree (induced z.J V) v = z.pad v+Shard.full z.J V a.θ v := by
  have := degree_mono (induced_sub z.J V) v
  rw [need,Shard.full,add_mul,one_mul]; unfold Shard.external; omega
theorem Protected.eq (a : Setup) (z : World) (V : Verts) (m : Mass) :
    Protected a z V m ↔ ∀ v ∈ V, need a z V v+degree (induced z.J V) v ≤ m v := by
  simp only [need_eq,Block.Protected]

theorem tally_ok (h : Tally.Rep a.n b V z.A) (old : u.1 ∈ V) (fit : u.2.1 < 2^a.n)
    (hm : z'.A u.1+u.2.2.1=z.A u.1) (hn : z'.A u.2.1=u.2.2.1)
    (ha : ∀ i ∈ V, i ≠ u.1 → z'.A i=z.A i) :
    Tally.Rep a.n (tally a.n b u) (insert u.2.1 V) z'.A := by
  rw [tally,h.get old,← hm,Nat.add_sub_cancel,← hn]
  have hh := reset_mass h (h.fit _ old) z'.A ha
  rw [insert_eq_of_mem old] at hh
  exact reset_mass hh fit z'.A (fun _ _ _ => rfl)

theorem more_volume (m : Mass) {v : ℕ} (hv : v ∉ V) (k : ℕ) :
    volume (Panel.increase (Panel.addOne m v) v k) (insert v V) = volume m V + (1+k) := by
  rw [volume,sum_insert hv,add_comm]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have he : j ≠ v := by rintro rfl; contradiction
    simp [Panel.increase,Panel.addOne,he]
  · simp [Panel.increase,Panel.addOne]

namespace P
def tally : Code ℝ (fun x : ℕ × Tally.Bag × NewPoint => Patch.tally x.1 x.2.1 x.2.2) :=
  let n := arg.fst
  let i := arg.snd.snd.fst
  let b := arg.snd.fst
  let k := arg.snd.snd.snd.snd.fst
  let amount := ((n.pair (b.pair i)).seq Tally.P.val).binary k .minusI
  let t := (n.pair (b.pair (i.pair amount))).seq Tally.P.change
  (n.pair (t.pair (arg.snd.snd.snd.fst.pair k))).seq Tally.P.change
def create : Code ℝ (fun x : ℕ × Packet × NewPoint => Patch.create x.1 x.2.1 x.2.2) :=
  let j := arg.snd.snd.snd.fst
  (((arg.snd.fst.fst.pair j).seq Panel.P.spawn).pair
    (j.pair arg.snd.snd.snd.snd.snd)).seq Panel.P.grow |>.pair
      ((arg.fst.pair (arg.snd.fst.snd.pair arg.snd.snd)).seq tally)
def prepare : Code ℝ (fun x : ℕ × Packet × Option NewPoint => Patch.prepare x.1 x.2.1 x.2.2) :=
  caseOpt arg.snd.snd arg.snd.fst
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq create)
theorem tally_time (n : ℕ) (b : Tally.Bag) (u : NewPoint) : tally.time (n,b,u) ≤ 920*(n+1) := by
  have := Tally.P.val_time n b u.1
  have := Tally.P.change_time n b u.1 (Tally.val n b u.1-u.2.2.1)
  have := Tally.P.change_time n (Tally.change n b u.1 (Tally.val n b u.1-u.2.2.1)) u.2.1 u.2.2.1
  unfold tally; scalar_time; omega
end P

end
end WM.Route.Patch
