import WeightedMatching.Notify.Receipt
namespace WM.Node
open Route.Refine Finset Scale
open Layer (Base)
open Canopy (height Ladder Stack state)
open Track (Scene)
open Atlas (Chart chart grid high low addr)
noncomputable section

abbrev Packet := Partition.Row × ℝ × ℝ
abbrev Data := Packet × ℕ
def value (u : Packet) := if decide (u.1.1=0) then 0 else u.1.2.1+u.2.1
def numerator (u : Packet) := u.1.2.1-value u
def denom (u : Packet) := u.1.2.2+u.2.2
def cap (u : Packet) := u.2.2

def parent (C : Chart) (u : ℕ) :=
  if decide ((C.packet u).1.1=0) then C.top else C.parent u
def datum (C : Chart) (u : ℕ) : Data := (C.packet u,parent C u)
def points (n : ℕ) (x : Track.State) (j : ℕ) : Packet :=
  (Partition.get n x.1 j,(Save.entry n x.2 j).2)
def up (n h : ℕ) (x : Stack) (i j : ℕ) :=
  if decide (h ≤ i+1) then Atlas.root h n else
    addr n (i+1) (Track.cur n (state x (i+1)) (Partition.sample n (state x i).1 j))
def request (n h : ℕ) (x : Stack) (i j : ℕ) : Data :=
  let w := points n (state x i) j
  (w,if decide (w.1.1=0) then Atlas.root h n else up n h x i j)
def inspect (n h : ℕ) (x : Stack) (u : ℕ) := request n h x (high n u) (low n u)
def formula (C : Chart) (u : ℕ) := value (C.packet u)

variable {B : Base} {D n h k i j u v : ℕ} {a : Scene} {p : Ladder} {x : Stack}
  {C K : Chart} {l : Notify.Log}

theorem positive : C.lit u ↔ 0<(C.packet u).1.1 := Save.lit_pos
theorem parent_eq (hu : C.lit u) : parent C u=C.parent u := by
  simp [parent,Nat.ne_of_gt (positive.mp hu)]
theorem parent_off (hu : ¬C.lit u) : parent C u=C.top := by
  rw [positive] at hu; simp [parent,show (C.packet u).1.1=0 by omega]

theorem same (hr : Notify.Frame C K l) (he : K.top=C.top)
    (hu : u ∈ C.nodes) (hn : u ∉ l.2.1) : datum K u=datum C u := by
  have hs := hr.quiet _ hu (fun hm => hn (hr.valid.includeAll hm))
  rw [datum,datum,hr.packet _ hu hn]
  by_cases hl : C.lit u
  · rw [parent_eq hl,parent_eq (hs.lit.mp hl),hs.parent hl]
  · rw [parent_off hl,parent_off (mt hs.lit.mpr hl),he]

theorem point_spec (hv : Canopy.Levels B k n h a p x) (hi : i<h) (hj : j<2^n) :
    points n (state x i) j=Track.packet B n a (p i) j := by
  have ho := hv i hi
  rw [points,Track.packet,ho.rows.rows j hj]
  exact Prod.ext rfl (Prod.ext (ho.shelf.amount hj) (ho.shelf.cost hj))

theorem up_spec (hc : C.Sound) (hv : Canopy.Levels C.B C.k C.n C.h C.a C.p x)
    (hi : i<C.h) (hj : j ∈ names C.B.X (C.here i)) :
    up C.n C.h x i j=C.father i j := by
  obtain ⟨hm,he⟩ := mem_fiber.mp ((hv _ hi).rows.sample hj)
  let v := Partition.sample C.n (state x i).1 j
  have hs : C.here i v=j := he
  have ht := hc.father hi hm
  rw [hs] at ht
  rw [up,ht]; simp only [decide_eq_true_eq]
  by_cases hh : i+1<C.h
  · rw [if_neg (not_le.mpr hh),if_pos hh,(hv _ hh).cur hm]; rfl
  · rw [if_pos (le_of_not_gt hh),if_neg hh]; rfl

theorem correct (hc : C.Sound) (hv : Canopy.Levels C.B C.k C.n C.h C.a C.p x)
    (hu : u ∈ C.nodes) : inspect C.n C.h x u=datum C u := by
  have hi := Atlas.in_grid.mp hu; have hj := Atlas.low_lt C.n u
  have he : points C.n (state x (high C.n u)) (low C.n u)=C.packet u :=
    point_spec hv hi hj
  rw [inspect,request,he,datum,parent]
  simp only [decide_eq_true_eq]
  split
  · rfl
  · next hh =>
    have ha : C.lit u := positive.mpr (by omega)
    rw [up_spec hc hv hi (hc.active_name ha)]; rfl

theorem initial (B : Base) (n k D : ℕ) (g : Save.Gains) (vs : List ℕ) (u : ℕ) :
    let C := chart B D n k (Scene.initial B g) (Canopy.seed vs)
    cap (C.packet u)=0 ∧ value (C.packet u)=0 ∧ denom (C.packet u)=0 := by
  have hs := Partition.cut_constant (show B.E ⊆ B.E from Subset.rfl)
  simp [cap,value,denom,Chart.packet,Chart.atNode,chart,Canopy.seed,Track.seed,Scene.initial,
    Track.packet,Partition.data,Save.countAt,Save.empty,Save.blank,hs,fiber]
end
end WM.Node
