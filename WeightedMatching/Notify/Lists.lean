import WeightedMatching.Atlas.Bounds
namespace WM.Notify
open Route.Refine Finset Machine Machine.Code
open Layer (Base Arc)
open Track (Scene Place)
open Canopy (Ladder Stack state note)
open Atlas (addr grid)
noncomputable section

def moved (h : ℕ) (x : Stack) (i : ℕ) : List ℕ :=
  if decide (i+1<h) then (note x (i+1)).2.2 else []
def upper (h n : ℕ) (x : Stack) (i : ℕ) := (moved h x i).map (Track.cur n (state x i))
def sparse (h n : ℕ) (x : Stack) (i : ℕ) := (note x i).2.1++upper h n x i
def dense (h n : ℕ) (x : Stack) (i : ℕ) := (note x i).1.2++sparse h n x i
def leaves (h : ℕ) (x : Stack) := (List.range h).flatMap fun i => (note x i).1.1
def collect (h n : ℕ) (f : ℕ → List ℕ) := (List.range h).flatMap fun i => (f i).map (addr n i)
def groups (h n : ℕ) (f : ℕ → List ℕ) := Trie.unique (Atlas.next n) id (collect h n f)
def links (h n : ℕ) (x : Stack) := groups h n (sparse h n x)
def localIDs (h n : ℕ) (x : Stack) := groups h n (dense h n x)
abbrev Log := List ℕ × List ℕ × List ℕ
def build (h n : ℕ) (x : Stack) : Log := (leaves h x,localIDs h n x,links h n x)
def cost (B : Base) (l : Log) := Save.bill (Partition.weight B) l.1+l.2.1.length+l.2.2.length

variable {B : Base} {k h n i v j D : ℕ} {x : Stack} {a d : Scene} {p q : Ladder}
  {f : ℕ → List ℕ}

theorem mem_leaves : v ∈ leaves h x ↔ ∃ i<h, v ∈ (note x i).1.1 := by simp [leaves]
theorem mem_moved : v ∈ moved h x i ↔ i+1<h ∧ v ∈ (note x (i+1)).2.2 := by
  by_cases he : i+1<h <;> simp [moved,he]
theorem mem_sparse :
    j ∈ sparse h n x i ↔ j ∈ (note x i).2.1 ∨
      ∃ v, (i+1<h ∧ v ∈ (note x (i+1)).2.2) ∧ Track.cur n (state x i) v=j := by
  simp [sparse,upper,mem_moved]
theorem mem_dense :
    j ∈ dense h n x i ↔ j ∈ (note x i).1.2 ∨ j ∈ sparse h n x i := List.mem_append
theorem mem_collect : v ∈ collect h n f ↔ ∃ i<h, ∃ j ∈ f i, addr n i j=v := by simp [collect]

structure Rows (h n : ℕ) (f : ℕ → List ℕ) : Prop where
  room : Atlas.root h n < 2^Atlas.next n
  fit : ∀ i < h, Trie.Fits n (f i)

namespace Rows
variable (ht : Rows h n f)
include ht
theorem in_grid (hv : v ∈ collect h n f) : v ∈ grid h n := by
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_collect.mp hv; exact Atlas.mem hi (ht.fit _ hi _ hj)
theorem bounded : Trie.Bounded (Atlas.next n) id (collect h n f) :=
  fun _ hv => (mem_range.mp (ht.in_grid hv)).trans ht.room
theorem eq (v : ℕ) : v ∈ groups h n f ↔ v ∈ collect h n f :=
  Trie.mem_unique ht.bounded (fun _ _ _ _ he => he) _
theorem point (hi : i<h) (hj : j<2^n) : addr n i j ∈ groups h n f ↔ j ∈ f i := by
  rw [ht.eq,mem_collect]
  refine ⟨?_,fun h => ⟨i,hi,j,h,rfl⟩⟩
  rintro ⟨b,hb,u,hu,he⟩
  have hf := ht.fit _ hb _ hu
  have hh := congrArg (Atlas.high n) he
  have hl := congrArg (Atlas.low n) he
  rw [Atlas.hi_addr hf,Atlas.hi_addr hj] at hh
  rw [Atlas.lo_addr hf,Atlas.lo_addr hj] at hl
  exact hh ▸ hl ▸ hu
theorem nodup : (groups h n f).Nodup := Trie.nodup ht.bounded
theorem inside : Save.onList (grid h n) (groups h n f) :=
  fun v hv => ht.in_grid ((ht.eq v).mp hv)
theorem length : (groups h n f).length ≤ (collect h n f).length := (Trie.unique_sub ht.bounded).length_le
end Rows

structure Data (B : Base) (n h : ℕ) (x : Stack) : Prop where
  sub : Save.onList B.X (leaves h x)
  sparse : Rows h n (Notify.sparse h n x)
  dense : Rows h n (Notify.dense h n x)

theorem data (hv : Canopy.Levels B k n h d q x) (hf : Canopy.Frame B n h a p d q x)
    (hr : Atlas.root h n<2^Atlas.next n) : Data B n h x := by
  have hs : Rows h n (sparse h n x) := by
    refine ⟨hr,fun i hi => Track.fits_append (hf i hi).edges ?_⟩
    intro j hj
    obtain ⟨v,hw,rfl⟩ := List.mem_map.mp hj
    obtain ⟨hu,hm⟩ := mem_moved.mp hw
    have hx := (hf _ hu).points _ hm
    rw [(hv i hi).cur hx]; exact (hv i hi).rows.bound hx
  refine ⟨?_,hs,⟨hr,fun i hi => Track.fits_append (hf i hi).rows (hs.fit _ hi)⟩⟩
  intro v hm; obtain ⟨i,hi,hu⟩ := mem_leaves.mp hm; exact (hf _ hi).touch _ hu

end
end WM.Notify
