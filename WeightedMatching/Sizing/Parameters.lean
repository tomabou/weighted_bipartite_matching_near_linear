import WeightedMatching.Pricing.Theorem

/-!
# A fixed-depth specialization

The slack between the exponents 9/8 and 5/4 permits a small fixed
positive power in the auxiliary computations. D is a fixed positive
integer, and the run-time input is (address depth, logarithmic size).
All game, repair and contraction depths are fixed at compilation.
-/
namespace WM.Sizing
open Route
open Repair (logOf bitsOf turns mult cap ratio base lossAt quality demandAt degreeAt)
noncomputable section

abbrev Size := ℕ × ℕ
def height (D : ℕ) := 8*D
def layers (D : ℕ) := 5*D
def lg (L : ℕ) := 8*L
def exponent (D L : ℕ) := 5 + L/D
def root (D L : ℕ) := 2^exponent D L
def pad (k : ℕ) := 16384*(k+1)^3
def first (D : ℕ) (a : Size) : Game.Env :=
  ((a.1,lg a.2),exponent D a.2,0)
def env (D : ℕ) (a : Size) : Game.Env :=
  let x := first D a
  (x.1, x.2.1, Game.jump x ^ (height D+1))
def start (d : ℕ) (x : Game.Env) : Repair.Rule :=
  let b := Game.width x
  let r := pad (Game.lg x)*b
  (x,(r,4*r*Game.lg x,0),4*(2^d*(4*Game.rate x)),b)
def room (d : ℕ) (p : Repair.Rule) : Repair.Rule :=
  (p.1,(ratio p,Repair.radius p,2*ratio p*demandAt p d),p.2.2)
def law (D : ℕ) (a : Size) :=
  room (height D) (start (height D) (env D a))
def config (d : ℕ) (p : Repair.Rule) : Pricing.Config :=
  (base p,p,quality p d+1)
def family (D : ℕ) : Pricing.Family := fun a => config (height D) (law D a)

structure Range (D : ℕ) (a : Size) : Prop where
  pos : 1 ≤ D
  large : D ≤ a.2
  fits : 16*a.2 ≤ a.1

variable {D L k : ℕ} {a : Size}
theorem root_pos (D L : ℕ) : 0 < root D L := pow_pos (by decide) _
theorem pad_large (k : ℕ) : 8*k ≤ pad k := by
  have : k+1 ≤ (k+1)^3 := Nat.le_self_pow (by decide) _
  unfold pad; omega
theorem pad_pos (k : ℕ) : 0 < pad k := by unfold pad; positivity
theorem exponent_large (hd : 0 < D) (L : ℕ) : L < exponent D L*D := by
  have := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (L/D))
  rw [exponent,add_comm,add_mul]
  rw [Nat.succ_mul] at this
  omega
theorem power (hd : 0 < D) (L : ℕ) : 2^L < root D L^D := by
  rw [root,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (exponent_large hd L)
theorem spare (L : ℕ) (h : 1 ≤ L) : 176*L+1 ≤ 2^(8*L) := by
  induction L with
  | zero => contradiction
  | succ L ih =>
    by_cases he : L=0
    · subst L; decide
    have := ih (by omega)
    rw [Nat.mul_succ 8,pow_add]; omega
theorem demand_eq (d i : ℕ) (p : Repair.Rule) : degreeAt (room d p) i = degreeAt p i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [degreeAt,degreeAt,ih]; rfl

namespace Range
variable (h : Range D a)
include h
theorem positive : 1 ≤ a.2 := h.pos.trans h.large
theorem index : (Game.rounds (env D a)+height D) * 2^lg a.2 ≤ 2^a.1 := by
  have hs : Game.rounds (env D a)+height D ≤ 2^(8*a.2) := by
    apply le_trans _ (spare _ h.positive)
    change 21*(8*a.2)+1+8*D ≤ _
    have := h.large; omega
  apply (Nat.mul_le_mul_right _ hs).trans
  rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by unfold lg; have := h.fits; omega)
theorem tuned : Game.Tuned (env D a) (height D) := by
  refine ⟨?_,?_,?_,?_,rfl⟩
  · change 2 ≤ 8*a.2; have := h.positive; omega
  · change 5+a.2/D ≤ 8*a.2; have := h.positive; have := Nat.div_le_self a.2 D; omega
  · change 2^5 ≤ 2^exponent D a.2
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  · exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans h.index
theorem size : 2^lg a.2 ≤ root D a.2^height D := by
  rw [root,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold lg height
  rw [mul_left_comm (exponent D a.2)]
  exact Nat.mul_le_mul_left _ (exponent_large h.pos _).le
theorem layers_ok : (2^a.2)^5 < root D a.2^layers D := by
  rw [layers,mul_comm D 5 |>.symm,pow_mul]
  exact Nat.pow_lt_pow_left (power h.pos _) (by decide)
omit h in
theorem ratio_bound : 8*lg a.2 * root D a.2 ≤ ratio (law D a) :=
  Nat.mul_le_mul_right _ (pad_large _)
theorem rules : Shard.Rules (law D a) (height D) (height D) (root D a.2) := by
  refine ⟨⟨h.tuned,?_,h.index,h.size,root_pos _ _,le_rfl,?_,le_rfl,?_⟩,
    root_pos _ _,(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 8))).trans (ratio_bound (D := D) (a := a))⟩
  · exact h.size.trans (Nat.pow_le_pow_right (root_pos D a.2) (Nat.le_add_right _ _))
  · exact Nat.mul_pos (pad_pos _) (root_pos _ _)
  · unfold law demandAt cap
    rw [demand_eq]
    exact le_rfl

theorem sized (hl : 2 ≤ a.2) :
    Pricing.Sized (family D a) a.1 a.2 (height D) (height D) (root D a.2) (layers D) := by
  refine ⟨⟨⟨h.rules,Nat.lt_succ_self _⟩,(ratio_bound (D := D) (a := a)),root_pos _ _⟩,rfl,?_,h.layers_ok⟩
  change 8*(2^a.2)^5 < 2^(8*a.2)
  rw [show 8 = 2^3 by rfl,← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)
end Range
end
end WM.Sizing
