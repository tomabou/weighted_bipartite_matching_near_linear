import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Scaling and deletion (§2)

The incidence map is used only through pricing, additivity of differences,
and the common price sum of a full solution. All quantification over
competitors or certificates lives in proofs.
-/
namespace WM.Scale
noncomputable section

abbrev Vec (ι : Type) := ι → ℝ

structure System (ι P : Type) where
  edges : Finset ι
  cost : Vec ι
  B : P → Vec ι
  demand : P → ℝ
  diff : ∀ p q, ∃ z, ∀ e, B z e = B p e - B q e

variable {ι P : Type} {G : System ι P} {X E : Finset ι}

def System.res (G : System ι P) (p : P) : Vec ι := fun e => G.cost e - G.B p e

structure Full (G : System ι P) (X : Finset ι) : Prop where
  sub : X ⊆ G.edges
  balance : ∀ p, ∑ e ∈ X, G.B p e = G.demand p

/-- A perfect solution and an optimal price, used only for analysis. -/
structure Certified (G : System ι P) (X : Finset ι) (p : P) : Prop where
  full : Full G X
  nonneg : ∀ e ∈ G.edges, 0 ≤ G.res p e
  zero : ∀ e ∈ X, G.res p e = 0

def dot (E : Finset ι) (x y : Vec ι) := ∑ e ∈ E, x e * y e
def norm (E : Finset ι) (w x : Vec ι) := ∑ e ∈ E, w e * |x e|
def l1 (E : Finset ι) (x : Vec ι) := ∑ e ∈ E, |x e|

def System.gain (G : System ι P) (E : Finset ι) (w : Vec ι) (d : P) : ℝ :=
  G.demand d - dot E w (G.B d)

def indicator [DecidableEq ι] (X : Finset ι) : Vec ι := fun e => if e ∈ X then 1 else 0

structure PriceSpec (G : System ι P) (E : Finset ι) (w : Vec ι) (K : ℝ)
    (p : P) (gamma : ℝ) : Prop where
  upper : norm E w (G.res p) ≤ gamma
  approx : ∀ z, gamma ≤ K * norm E w (G.res z)

structure CutSpec (G : System ι P) (E : Finset ι) (w : Vec ι) (K : ℝ)
    (d : P) (J : ℝ) : Prop where
  pos : 0 < J
  nonneg : 0 ≤ G.gain E w d
  upper : norm E w (G.B d) ≤ J
  approx : ∀ z, J * |G.gain E w z| ≤ K * G.gain E w d * norm E w (G.B z)

/-- The proof uses no access to the internal representation of a query. -/
structure Query (P : Type) where
  p : P
  gamma : ℝ
  d : P
  J : ℝ

def delta (K : ℝ) := 1 / (16 * K^2)
def eps (K : ℝ) := delta K / 8
def eta (K : ℝ) := delta K / 64
def tol (M : ℝ) := 1 / M^40
def floorVal (t : ℝ) := max t (1/4)
def slope (t : ℝ) := 1 / floorVal t

/-- Mathematical state. Coordinates of deleted edges are frozen. -/
structure State (ι : Type) where
  live : Finset ι
  s : Vec ι
  w : Vec ι

def State.start (G : System ι P) : State ι := ⟨G.edges, fun _ => 1, fun _ => 1⟩
def State.u (S : State ι) : Vec ι := fun e => slope (S.s e)

structure Valid (G : System ι P) (M K : ℝ) (S : State ι) : Prop where
  sub : S.live ⊆ G.edges
  rel : ∀ e ∈ S.live, |S.u e - S.w e| ≤ eps K * S.w e
  lower : ∀ e ∈ S.live, 1 / (2 * M^4) ≤ S.w e
  upper : ∀ e ∈ S.live, S.w e ≤ 5

structure Answer (G : System ι P) (K : ℝ) (S : State ι) (q : Query P) : Prop where
  price : PriceSpec G S.live S.w K q.p q.gamma
  cut : CutSpec G S.live S.w K q.d q.J

def target (G : System ι P) (K : ℝ) (S : State ι) (q : Query P) : Vec ι :=
  if delta K * q.J ≤ G.gain S.live S.w q.d then
    fun e => -(eta K / q.J) * G.B q.d e
  else
    fun e => (eta K / q.gamma) * G.res q.p e

/-- Full step specification. The reported edges are exactly the ones
on which a coefficient may change. -/
structure Step (G : System ι P) (M K : ℝ) (S T : State ι) (q : Query P)
    (H : Finset ι) : Prop where
  answer : Answer G K S q
  positive : 0 < q.gamma
  error : l1 S.live (fun e => T.s e - S.s e - target G K S q e) ≤ tol M
  frozen : ∀ e ∉ S.live, T.s e = S.s e
  reports : H ⊆ S.live
  survivors : ∀ e, e ∈ T.live ↔ e ∈ S.live ∧ (e ∉ H ∨ T.s e ≤ M^4)
  unchanged : ∀ e ∈ S.live, e ∉ H → T.w e = S.w e
  valid : Valid G M K T

variable {M K : ℝ} {S T : State ι} {q : Query P} {w x y : Vec ι}

theorem dot_indicator [DecidableEq ι] (h : X ⊆ E) (x : Vec ι) :
    dot E (indicator X) x = ∑ e ∈ X, x e := by
  simpa only [dot, indicator, ite_mul, one_mul, zero_mul, Set.indicator, Finset.mem_coe]
    using Finset.sum_indicator_subset x h

theorem Full.sum_res {p : P} (h : Full G X) :
    ∑ e ∈ X, G.res p e = (∑ e ∈ X, G.cost e) - G.demand p := by
  simp only [System.res, Finset.sum_sub_distrib, h.balance]

theorem Certified.cost {p : P} (h : Certified G X p) :
    (∑ e ∈ X, G.cost e) = G.demand p := by
  apply sub_eq_zero.mp
  rw [← h.full.sum_res]
  exact Finset.sum_eq_zero h.zero

theorem Certified.optimal {p : P} (h : Certified G X p) {Y : Finset ι} (hy : Full G Y) :
    (∑ e ∈ X, G.cost e) ≤ ∑ e ∈ Y, G.cost e := by
  rw [h.cost, ← sub_nonneg, ← hy.sum_res]
  exact Finset.sum_nonneg fun e he => h.nonneg _ (hy.sub he)

theorem norm_nonneg (hw : ∀ e ∈ E, 0 ≤ w e) (x : Vec ι) : 0 ≤ norm E w x :=
  Finset.sum_nonneg fun _ he => mul_nonneg (hw _ he) (abs_nonneg _)

theorem norm_sub (hw : ∀ e ∈ E, 0 ≤ w e) (x y : Vec ι) :
    norm E w (fun e => x e - y e) ≤ norm E w x + norm E w y := by
  unfold norm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hw _ he)

theorem norm_scale (E : Finset ι) (w x : Vec ι) (r : ℝ) :
    norm E w (fun e => r * x e) = |r| * norm E w x := by
  unfold norm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [abs_mul]
  ring

theorem dot_scale (E : Finset ι) (w x : Vec ι) (r : ℝ) :
    dot E w (fun e => r * x e) = r * dot E w x := by
  unfold dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dot_sub_left (E : Finset ι) (x y w : Vec ι) :
    dot E (fun e => x e - y e) w = dot E x w - dot E y w := by
  simp only [dot, sub_mul, Finset.sum_sub_distrib]

theorem dot_sub_right (E : Finset ι) (w x y : Vec ι) :
    dot E w (fun e => x e - y e) = dot E w x - dot E w y := by
  simp only [dot, mul_sub, Finset.sum_sub_distrib]

theorem dot_rel {r : ℝ} (h : ∀ e ∈ E, |x e| ≤ r * w e) (y : Vec ι) :
    |dot E x y| ≤ r * norm E w y := by
  unfold norm dot
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum (fun e he => ?_)
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ he) (abs_nonneg _)

theorem dot_const_bound {r : ℝ} (h : ∀ e ∈ E, |x e| ≤ r) (y : Vec ι) :
    |dot E x y| ≤ r * l1 E y := by
  unfold l1 dot
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum (fun e he => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h _ he) (abs_nonneg _)

end
end WM.Scale
