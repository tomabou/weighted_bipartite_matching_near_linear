import WeightedMatching.Notify.Time

namespace WM.Atlas.Chart
noncomputable section
def packet (C : Chart) (u : ℕ) :=
  C.atNode (fun i j => Track.packet C.B C.n C.a (C.p i) j) u
def lit (C : Chart) := C.atNode C.active
def parent (C : Chart) := C.atNode C.father
def value (C : Chart) := C.atNode C.t
end
end WM.Atlas.Chart

namespace WM.Notify
open Route.Refine Finset Machine Machine.Code
open Layer (Base)
open Canopy (Stack note state height Ladder)
open Track (Scene)
open Atlas (Chart chart addr grid high low)
noncomputable section

structure Still (C K : Chart) (u : ℕ) : Prop where
  lit : C.lit u ↔ K.lit u
  same : K.value u=C.value u
  parent : C.lit u → K.parent u=C.parent u

structure Valid (B : Base) (n h : ℕ) (l : Log) : Prop where
  sub : Save.onList B.X l.1
  rows : Save.onList (grid h n) l.2.1
  rowsUnique : l.2.1.Nodup
  changes : Save.onList (grid h n) l.2.2
  unique : l.2.2.Nodup
  includeAll : l.2.2 ⊆ l.2.1

structure Frame (C K : Chart) (l : Log) : Prop where
  valid : Valid C.B C.n C.h l
  owner : ∀ v ∈ C.B.X, v ∉ l.1 → ∀ i<C.h, K.here i v=C.here i v ∧
    Track.location (K.p i) v=Track.location (C.p i) v
  packet : ∀ u ∈ C.nodes, u ∉ l.2.1 → K.packet u=C.packet u
  quiet : ∀ u ∈ C.nodes, u ∉ l.2.2 → Still C K u

variable {B : Base} {h n k D v i j u N : ℕ} {x y : Canopy.Device} {a d : Scene} {p q : Ladder}
  {z : Stack} {C K : Chart} {l : Log}

theorem Data.valid (ha : Data B n h z) : Valid B n h (build h n z) := by
  refine ⟨ha.sub,ha.dense.inside,ha.dense.nodup,ha.sparse.inside,ha.sparse.nodup,?_⟩
  intro v hv
  apply (ha.dense.eq _).mpr
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_collect.mp ((ha.sparse.eq _).mp hv)
  exact mem_collect.mpr ⟨i,hi,j,mem_dense.mpr (.inr hj),rfl⟩

theorem quiet (hc : (chart B D n k a p).Sound) (hd : (chart B D n k d q).Sound)
    (hx : Canopy.Levels B k n (height D) d q z) (hf : Canopy.Frame B n (height D) a p d q z)
    (hi : i<height D) (hj : j<2^n) (hn : j ∉ sparse (height D) n z i) :
    Still (chart B D n k a p) (chart B D n k d q) (addr n i j) := by
  rw [mem_sparse,not_or] at hn
  obtain ⟨ha,hb,he⟩ := (hf i hi).sparse j hn.1
  have ht : ∀ (s : Scene) (w : Ladder), (chart B D n k s w).lit (addr n i j) ↔
      Save.lit s.Z (w i).r j := by
    intro s w; simp only [Chart.lit,Chart.atNode,Chart.active,Chart.here,chart,Atlas.hi_addr hj,Atlas.lo_addr hj]
  refine ⟨(ht a p).trans (ha.trans (ht d q).symm),?_,?_⟩
  · simpa only [Chart.value,Chart.atNode,Chart.t,Chart.slot,chart,Atlas.hi_addr hj,Atlas.lo_addr hj] using hb
  · intro hu
    obtain ⟨v,hv,hr⟩ := Save.lit_iff.mp ((ht a p).mp hu)
    have hm := he v hv hr
    have hy := hc.marks hv
    change v ∈ B.X at hy
    simp only [Chart.parent,Chart.atNode,chart,Atlas.hi_addr hj,Atlas.lo_addr hj]
    change (chart B D n k d q).father i j=(chart B D n k a p).father i j
    have h₁ := hc.father hi hy
    have h₂ := hd.father hi hy
    change (chart B D n k a p).father i ((p i).r v)=
      if i+1<height D then addr n (i+1) ((p (i+1)).r v) else Atlas.root (height D) n at h₁
    change (chart B D n k d q).father i ((q i).r v)=
      if i+1<height D then addr n (i+1) ((q (i+1)).r v) else Atlas.root (height D) n at h₂
    rw [hr] at h₁; rw [hm] at h₂; rw [h₁,h₂]
    split
    · next h₃ =>
      have hl : v ∉ (note z (i+1)).2.2 :=
        fun hl => hn.2 ⟨v,⟨h₃,hl⟩,((hx i hi).cur hy).trans hm⟩
      rw [(hf _ h₃).moved _ hv hl]
    · rfl

theorem packets (hf : Canopy.Frame B n (height D) a p d q z) (ht : Data B n (height D) z)
    (hu : u ∈ grid (height D) n) (hn : u ∉ localIDs (height D) n z) :
    (chart B D n k d q).packet u=(chart B D n k a p).packet u := by
  have hi := Atlas.in_grid.mp hu
  have hh := ht.dense.point hi (Atlas.low_lt n u)
  rw [Atlas.addr_id] at hh
  exact (hf _ hi).data _ (fun hm => hn (hh.mpr (mem_dense.mpr (.inl hm))))

theorem frame (hc : (chart B D n k a p).Sound) (hd : (chart B D n k d q).Sound)
    (hx : Canopy.Levels B k n (height D) d q z) (hf : Canopy.Frame B n (height D) a p d q z)
    (ht : Data B n (height D) z) :
    Frame (chart B D n k a p) (chart B D n k d q) (build (height D) n z) := by
  refine ⟨ht.valid,?_,fun _ hu hn => packets hf ht hu hn,?_⟩
  · intro v hv hn i hi
    exact (hf i hi).owner v hv (fun hm => hn (mem_leaves.mpr ⟨i,hi,hm⟩))
  · intro u hu hn
    have hi : high n u < height D := Atlas.in_grid.mp hu
    have hh := ht.sparse.point hi (Atlas.low_lt n u)
    rw [Atlas.addr_id] at hh
    have h' := quiet hc hd hx hf hi (Atlas.low_lt n u) (mt hh.mpr hn)
    rwa [Atlas.addr_id] at h'

end
end WM.Notify
