import WeightedMatching.Tower.Extension
import WeightedMatching.Sizing.Robust

/-! Numerical conditions for the shrinking tree. There is a last,
empty quotient at depth 14D. The setup is the same as for pricing. -/
namespace WM.Ruler
open Sizing
noncomputable section

def depth (D : ℕ) := 14*D
def digits (n : ℕ) := n/2
def size (L : ℕ) : ℕ := 2^L

structure Wide (D n L : ℕ) : Prop where
  pos : 1 ≤ D
  large : 5*D ≤ L
  log : 16 ≤ L
  address : 128*L ≤ n

variable {D n L N i : ℕ}

theorem plenty (h : 16 ≤ L) : 200*(8*L+1) ≤ size L := by
  induction L,h using Nat.le_induction with
  | base => decide
  | succ L _ ih => unfold size at *; rw [pow_succ]; omega
theorem size_pos (L : ℕ) : 0 < size L := pow_pos (by decide) _
theorem size_pow (L k : ℕ) : size L^k=2^(k*L) := by rw [size,← pow_mul,mul_comm]

namespace Wide
variable (h : Wide D n L)
include h
theorem range : Range D (n,L) := ⟨h.pos,by have := h.large; omega,by have := h.address; omega⟩
theorem four : 4 ≤ size L := (show 4 ≤ 200*(8*L+1) by omega).trans (plenty h.log)
theorem room (hs : N ≤ size L^2) : N < 2^n := by
  rw [size_pow] at hs
  exact hs.trans_lt (Nat.pow_lt_pow_right (by decide) (by have := h.address; have := h.log; omega))
theorem root_max : root D L ^ D ≤ size L^2 := by
  rw [root,← pow_mul,size_pow]
  apply Nat.pow_le_pow_right (by decide)
  rw [exponent,add_mul]; have := Nat.div_mul_le_self L D; have := h.large; omega
theorem root_small : root D L ≤ size L^2 :=
  (Nat.le_self_pow (show D≠0 by have := h.pos; omega) _).trans h.root_max
theorem bounded (hi : i ≤ depth D) : root D L^i ≤ size L^28 := by
  apply le_trans (Nat.pow_le_pow_right (root_pos D L) hi)
  rw [depth,mul_comm, pow_mul,show 28=2*14 by rfl,pow_mul]
  exact Nat.pow_le_pow_left h.root_max _
theorem high : size L^14 < root D L ^ depth D := by
  rw [depth,mul_comm,pow_mul]
  exact Nat.pow_lt_pow_left (power h.pos _) (by decide)
theorem space (hs : N ≤ size L^2) :
    2*(100*(lg L+1)*root D L*N)<2^lg L := by
  rw [show 2*(100*(lg L+1)*root D L*N)=200*(8*L+1)*root D L*N by unfold lg; ring]
  apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (plenty h.log) h.root_small) hs)
  rw [← pow_succ',← pow_add,size_pow,lg]
  exact Nat.pow_lt_pow_right (by decide) (by have := h.log; omega)
theorem radix (hn : N ≤ size L^2) (hi : i ≤ depth D) :
    N*root D L^i < 2^digits n := by
  apply lt_of_le_of_lt (Nat.mul_le_mul hn (h.bounded hi))
  rw [← pow_add,size_pow,digits]
  exact Nat.pow_lt_pow_right (by decide) (by have := h.log; have := h.address; omega)
theorem last :
    (2*root D L+1)*size L^10 < root D L ^ depth D := by
  apply lt_of_le_of_lt _ h.high
  rw [show 14=4+10 by rfl,pow_add]
  apply Nat.mul_le_mul_right
  have hf := h.four; have := h.root_small
  have hh : 4 ≤ size L^2 := hf.trans (Nat.le_self_pow (by decide) _)
  have := Nat.mul_le_mul_right (size L^2) hh
  rw [show 4=2+2 by rfl,pow_add]; omega

end Wide
end
end WM.Ruler
