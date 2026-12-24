import WeightedMatching.Cable.Tick
import WeightedMatching.Tabulate
namespace WM.Cable
open Batch Machine Finset
noncomputable section

abbrev Port := ℕ × ℝ
abbrev Row := List Port
abbrev Board := ℕ → Row
abbrev Data := Signal ℕ
def idle : Port := (0,1)
def out (j : ℕ) := 4*j+1
def cur (v : ℕ) := 4*v+2
def held (v : ℕ) := out (2*v)
def fixed := 3
def width (h : ℕ) := 4*h+1
def Ok (n : ℕ) (p : Port) := p.1<2^n ∧ p.2≠0
def Fits (n b : ℕ) (r : Row) := r.length≤b ∧ ∀ p ∈ r, Ok n p
def input (z : Data) (p : Port) := Tick.mul p.2 (z p.1)
def pull (z : Data) (r : Row) := (r.map (input z)).sum
def port (r : Row) (k : ℕ) := slot k r idle
def board (y : Board) (z : Data) : Data := fun v => pull z (y v)
def pin (i : ℕ) (a : ℝ) : Port := if decide (0≤a) && decide (a≤0) then idle else (i,a)
def pair (i j : ℕ) : Row := if decide (i=j) then [idle,idle] else [(i,1),(j,0-1)]
def copies (k : ℕ) : Row := [(out (2*k+1),1)]
def flat (h : ℕ) (f : ℕ → Row) := (List.range h).flatMap f

variable {i j k n h b : ℕ} {r : Row} {p : Port} {z : Data}
@[simp] theorem out_eq : out i=out j ↔ i=j := by unfold out; omega
@[simp] theorem cur_eq : cur i=cur j ↔ i=j := by unfold cur; omega
@[simp] theorem held_eq : held i=held j ↔ i=j := by unfold held; simp
@[simp] theorem cur_ne_out (i j : ℕ) : cur i≠out j := by unfold cur out; omega
@[simp] theorem out_ne_cur (i j : ℕ) : out i≠cur j := (cur_ne_out j i).symm
@[simp] theorem out_ne_fixed (i : ℕ) : out i≠fixed := by unfold out fixed; omega
@[simp] theorem cur_ne_fixed (i : ℕ) : cur i≠fixed := by unfold cur fixed; omega
@[simp] theorem held_ne_copy (i j : ℕ) : held i≠out (2*j+1) := by unfold held; simp; omega
@[simp] theorem out_ne_zero (i : ℕ) : out i≠0 := by unfold out; omega
@[simp] theorem cur_ne_zero (i : ℕ) : cur i≠0 := by unfold cur; omega
theorem ok_idle (n : ℕ) : Ok n idle := ⟨Nat.two_pow_pos n,one_ne_zero⟩
theorem Fits.port_ok (hr : Fits n b r) (k : ℕ) : Ok n (port r k) := by
  by_cases h : k<r.length
  · rw [port,slot,List.getElem?_eq_getElem h,Option.getD_some]; exact hr.2 _ (List.getElem_mem h)
  · rw [port,slot_last _ (Nat.le_of_not_lt h)]; exact ok_idle _
@[simp] theorem pull_nil (z : Data) : pull z []=0 := rfl
@[simp] theorem pull_cons (z : Data) (p : Port) (r : Row) :
    pull z (p::r)=input z p+pull z r := by simp [pull]
@[simp] theorem pull_append (z : Data) (r s : Row) : pull z (r++s)=pull z r+pull z s := by simp [pull]
theorem pull_flat (z : Data) (h : ℕ) (f : ℕ → Row) : pull z (flat h f)=∑ i ∈ range h, pull z (f i) := by
  induction h with
  | zero => simp [flat]
  | succ h ih => rw [flat,List.range_succ,List.flatMap_append,pull_append,← flat,ih,sum_range_succ]; simp
theorem idle_input (hz : z 0=0) : input z idle=0 := by simp [input,idle,hz]

theorem pull_eq (hz : z 0=0) (hr : r.length≤b) :
    pull z r=∑ i ∈ range b, input z (port r i) := by
  induction b generalizing r with
  | zero => have := List.eq_nil_of_length_eq_zero (by omega : r.length=0); simp [this]
  | succ b ih =>
    cases r with
    | nil => simp [port,slot,idle_input hz]
    | cons a r =>
      have he (i : ℕ) : port (a::r) (i+1)=port r i := by simp [port,slot]
      rw [sum_range_succ',pull_cons,ih (by simpa using hr)]
      simp only [he,show port (a::r) 0=a from rfl,add_comm]

theorem pin_ok (hi : i<2^n) (a : ℝ) : Ok n (pin i a) := by
  rw [pin]; split
  · exact ok_idle n
  · next ha => exact ⟨hi,fun he => ha (by simp [show a=0 from he])⟩
theorem input_pin (hz : z 0=0) (i : ℕ) (a : ℝ) : input z (pin i a)=Tick.mul a (z i) := by
  rw [pin]; split
  · next ha =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ha
    rw [idle_input hz,le_antisymm ha.2 ha.1,Tick.zero_scale]
  · rfl
@[simp] theorem length_pair (i j : ℕ) : (pair i j).length=2 := by rw [pair]; split <;> rfl
theorem pair_ok (hi : i<2^n) (hj : j<2^n) (hp : p ∈ pair i j) : Ok n p := by
  rw [pair] at hp; split at hp
  · simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hp; exact hp.symm ▸ ok_idle n
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact ⟨hi,one_ne_zero⟩
    · exact ⟨hj,by simp⟩
theorem pull_pair (hz : z 0=0) (i j : ℕ) :
    pull z (pair i j)=if i=j then 0 else z i+Tick.mul (-1) (z j) := by
  simp only [pair,decide_eq_true_eq]; split
  · simp [idle_input hz]
  · simp [input]
end
end WM.Cable
