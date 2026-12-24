import WeightedMatching.Node.Snapshot
namespace WM.Flow
open Scale Finset Node
open Atlas (Chart high low)
open Layer (Arc SetE)
open Save (amount)
open Lift (Diagram)
noncomputable section

/-- Semantics of a sparse table. The address space is never scanned. -/
def gain (n : ℕ) (g : Save.Gains) (q : Vec ℕ) :=
  dot (range (2^n)) q (Gain.price n g)
def extra (n : ℕ) (X : Route.Verts) (g : Save.Gains) (q : Vec ℕ) :=
  ∑ v ∈ range (2^n) \ X, q v * Gain.price n g v
def base (n : ℕ) (X : Route.Verts) (g : Save.Gains) (top : ℕ) (q : Vec ℕ) :=
  extra n X g q + q top * amount n g X
def term (q : Vec ℕ) (u : ℕ) (a : Record) := (q u-q a.2.2)*a.2.1
def expression (C : Chart) (q : Vec ℕ) :=
  base C.n C.B.X C.a.g C.top q + ∑ u ∈ C.nodes, term q u (row C u)
def Carries (C : Chart) (g : Save.Gains) :=
  gain (Atlas.next C.n) g=expression C

variable {C : Chart} {v i j u : ℕ} {F : SetE} {b : Vec ℕ} {r : ℝ}
theorem direct_amount (h : C.Sound) (hi : i<C.h) (j : ℕ) :
    value (Track.packet C.B C.n C.a (C.p i) j)=amount C.n C.a.g (C.past i j) := by
  by_cases ha : C.active i j
  · have hp := (Save.lit_pos.mp ha).ne'
    have he : C.past i j=C.current i j ∪ (C.slot i j).1 := by
      ext v; rw [Chart.past_mem,mem_union,and_iff_right ha]
    rw [he,amount,Chart.current,sum_union (h.fits hi j).apart]
    simp only [value,Track.packet,Partition.data,decide_eq_true_eq,Chart.here] at *
    rw [if_neg hp]; rfl
  · have hz : Save.countAt C.a.Z (C.here i) j=0 :=
      Nat.eq_zero_of_not_pos (fun hp => ha (Save.lit_pos.mpr hp))
    have he : C.past i j=∅ :=
      eq_empty_of_forall_notMem (fun _ hm => ha (Chart.past_mem.mp hm).1)
    change (if decide (Save.countAt C.a.Z (C.here i) j=0) then 0 else _)=_
    rw [he,hz]; simp [amount]
theorem stored (h : C.Sound) (hu : u ∈ C.nodes) :
    formula C u=amount C.n C.a.g (C.past (high C.n u) (low C.n u)) :=
  direct_amount h (Atlas.in_grid.mp hu) _
theorem stored_diff (C : Chart) (u : ℕ) (q : Vec ℕ) :
    term q u (row C u)=C.diff q u*formula C u := by
  change (q u-q (parent C u))*formula C u=_
  by_cases ha : C.lit u
  · rw [parent_eq ha]; rfl
  · have he : formula C u=0 := by
      rw [positive] at ha
      simp [formula,value,Nat.eq_zero_of_not_pos ha]
    rw [he,mul_zero,mul_zero]

theorem local_gain (h : C.Sound) (F : SetE) (b : Vec ℕ) (r : ℝ) (hu : u ∈ C.nodes) :
    gain C.n C.a.g ((C.diagram F b r).localDir u)=numerator (C.packet u) := by
  have hi := Atlas.in_grid.mp hu
  have hj := Atlas.low_lt C.n u
  erw [gain,Diagram.localDir,dot_sub_left _ (indicator (C.live (high C.n u) (low C.n u))) (indicator (C.saved (high C.n u) (low C.n u))) _,dot_indicator (Chart.live_sub h hj (high C.n u)),
    dot_indicator (Chart.saved_sub h hi hj)]
  change amount C.n C.a.g (C.live (high C.n u) (low C.n u))-amount C.n C.a.g (C.saved (high C.n u) (low C.n u))=amount C.n C.a.g (C.current (high C.n u) (low C.n u))-formula C u
  rw [stored h hu,Chart.live,Chart.saved]
  split
  · next hd => rw [(h.outside hd).1,(h.outside hd).2.1,sub_self,sub_self]
  · rfl

theorem denom_eq (h : C.Sound) (F : SetE) (b : Vec ℕ) (r : ℝ) (u : ℕ) :
    (C.diagram F b r).J u=denom (C.packet u) := by rw [Diagram.J,h.a_eq]; rfl
end
end WM.Flow
