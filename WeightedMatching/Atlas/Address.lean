import WeightedMatching.Canopy.Start
import WeightedMatching.Lift.Cut

/-! A node is addressed by a height and a name. The rectangular
index set is used only for sums in the proof. No rectangle is built. -/
namespace WM.Atlas
open Route.Refine Finset Machine Machine.Code
open Canopy (height)
open Route.Game.P (width width_time)
noncomputable section

def addr (n i j : ℕ) := 2^n*i+j
def high (n u : ℕ) := u/2^n
def low (n u : ℕ) := u%2^n
def root (h n : ℕ) := h*2^n
def grid (h n : ℕ) := range (root h n)
def next (n : ℕ) := 4*n

variable {n i j h v D k : ℕ}

theorem base_pos (n : ℕ) : 0<2^n := pow_pos (by decide) _
theorem hi_addr (hj : j<2^n) (i : ℕ) : high n (addr n i j)=i := by
  rw [high,addr,Nat.mul_add_div (base_pos n),Nat.div_eq_of_lt hj,add_zero]
theorem lo_addr (hj : j<2^n) (i : ℕ) : low n (addr n i j)=j := by
  rw [low,addr,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
@[simp] theorem addr_zero (n j : ℕ) : addr n 0 j=j := by simp [addr]
@[simp] theorem addr_id (n v : ℕ) : addr n (high n v) (low n v)=v := Nat.div_add_mod v _
theorem low_lt (n v : ℕ) : low n v<2^n := Nat.mod_lt _ (base_pos _)
theorem in_grid : v ∈ grid h n ↔ high n v<h := by rw [grid,mem_range,high,Nat.div_lt_iff_lt_mul (base_pos n)]; rfl
theorem mem (hi : i<h) (hj : j<2^n) : addr n i j ∈ grid h n := by rw [in_grid,hi_addr hj]; exact hi
theorem node_lt (hi : i<h) (hj : j<2^n) : addr n i j < root h n := mem_range.mp (mem hi hj)
theorem high_zero (hj : j<2^n) : high n j=0 := Nat.div_eq_of_lt hj
theorem low_zero (hj : j<2^n) : low n j=j := Nat.mod_eq_of_lt hj

theorem grid_sum {M : Type} [AddCommMonoid M] (h n : ℕ) (f : ℕ → M) :
    ∑ v ∈ grid h n, f v=∑ i ∈ range h, ∑ j ∈ range (2^n), f (addr n i j) := by
  rw [← sum_product']
  refine sum_bij' (fun v _ => (high n v,low n v)) (fun ij _ => addr n ij.1 ij.2)
    (fun _ hv => mem_product.mpr ⟨mem_range.mpr (in_grid.mp hv),mem_range.mpr (low_lt ..)⟩)
    (fun _ hij => mem (mem_range.mp (mem_product.mp hij).1) (mem_range.mp (mem_product.mp hij).2))
    (fun _ _ => addr_id ..) ?_ (fun v _ => (congrArg f (addr_id n v)).symm)
  rintro ⟨i,j⟩ hij
  have hj := mem_range.mp (mem_product.mp hij).2
  simp only [hi_addr hj,lo_addr hj]

theorem root_room (hw : Ruler.Wide D n k) : 2*root (height D) n+1<2^Ruler.digits (next n) := by
  rw [show Ruler.digits (next n)=n+n by unfold Ruler.digits next; omega,pow_add,root]
  have := hw.large; have := hw.log; have := hw.address
  have hh := Ruler.plenty hw.log
  have hu := Nat.pow_le_pow_right (n:=2) (by decide) (show k≤n by omega)
  unfold Ruler.size at hh
  have ht : 2*height D+2≤2^n := by unfold height Ruler.depth; omega
  have := Nat.mul_le_mul_right (2^n) ht
  have := base_pos n
  ring_nf at *; omega
theorem upper (hw : Ruler.Wide D n k) : root (height D) n<2^next n := by
  have hh := root_room hw
  have := Nat.pow_le_pow_right (n:=2) (by decide) (show Ruler.digits (next n)≤next n by unfold Ruler.digits; omega)
  omega

namespace P
def addr : Code ℝ (fun a : ℕ × ℕ × ℕ => Atlas.addr a.1 a.2.1 a.2.2) :=
  ((arg.fst.seq width).binary arg.snd.fst .mulI).binary arg.snd.snd .plusI
def high : Code ℝ (fun a : ℕ × ℕ => Atlas.high a.1 a.2) :=
  arg.snd.binary (arg.fst.seq width) .divI
def low : Code ℝ (fun a : ℕ × ℕ => Atlas.low a.1 a.2) :=
  (arg.snd.binary ((arg.fst.seq width).binary high .mulI) .minusI).castFun
    (fun _ => Nat.mod_eq_sub_mul_div.symm)
def root : Code ℝ (fun a : ℕ × ℕ => Atlas.root a.1 a.2) :=
  arg.fst.binary (arg.snd.seq width) .mulI
def next : Code ℝ Atlas.next := (nat 4).binary arg .mulI
theorem addr_time (n i j : ℕ) : addr.time (n,i,j) ≤ 22*n+50 := by
  have := width_time n; unfold addr; scalar_time; omega
theorem high_time (n i : ℕ) : high.time (n,i) ≤ 22*n+30 := by
  have := width_time n; unfold high; scalar_time; omega
theorem low_time (n i : ℕ) : low.time (n,i) ≤ 44*n+65 := by
  have := width_time n; have := high_time n i; rw [low,time_castFun]; scalar_time; omega
theorem root_time (h n : ℕ) : root.time (h,n) ≤ 22*n+30 := by
  have := width_time n; unfold root; scalar_time; omega
end P
end
end WM.Atlas
