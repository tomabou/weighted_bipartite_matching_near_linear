import WeightedMatching.Tree.Correct

/-! Weighted incidence problems at arbitrary levels of the recursion. A gain
is a functional. Its witness as a linear combination of edge differences
is used only in the proofs. -/
namespace WM.Lift
open Scale Tree
noncomputable section

structure Net (ι V : Type) where
  E : Finset ι
  D : Ends ι V
  w : Vec ι
  c : Vec ι

variable {ι V : Type}

namespace Net

def pos (G : Net ι V) := ∀ e ∈ G.E, 0 < G.w e

def res (G : Net ι V) (p : Vec V) : Vec ι := fun e => G.c e - G.D.B p e

def R (G : Net ι V) (p : Vec V) := norm G.E G.w (G.res p)

def tv (G : Net ι V) (p : Vec V) := norm G.E G.w (G.D.B p)

structure Price (G : Net ι V) (k : ℝ) (p : Vec V) (r : ℝ) : Prop where
  upper : G.R p ≤ r
  approx : ∀ z, r ≤ k * G.R z

structure Cut (G : Net ι V) (g : Vec V → ℝ) (k : ℝ) (d : Vec V) (j : ℝ) : Prop where
  pos : 0 < j
  nonneg : 0 ≤ g d
  upper : G.tv d ≤ j
  approx : ∀ z, j * |g z| ≤ k * g d * G.tv z

structure Oracle (G : Net ι V) (g : Vec V → ℝ) (k : ℝ) (q : Query (Vec V)) : Prop where
  price : G.Price k q.p q.gamma
  cut : G.Cut g k q.d q.J

variable {G : Net ι V} {g : Vec V → ℝ} {x : Vec V}

theorem pos.R (h : G.pos) (p : Vec V) : 0 ≤ G.R p :=
  norm_nonneg (fun _ he => (h _ he).le) _

theorem pos.tv (h : G.pos) (p : Vec V) : 0 ≤ G.tv p :=
  norm_nonneg (fun _ he => (h _ he).le) _

theorem gain_zero (h : G.pos) (hr : Represented G.D G.E g) (hx : G.tv x ≤ 0) : g x = 0 := by
  obtain ⟨a,ha⟩ := hr
  have ht := le_antisymm hx (h.tv x)
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun e he => mul_nonneg (h e he).le (abs_nonneg (G.D.B x e)))).mp ht
  rw [ha,dot]
  apply Finset.sum_eq_zero
  intro e hmem
  have hz := abs_eq_zero.mp ((mul_eq_zero.mp (he e hmem)).resolve_left (h e hmem).ne')
  rw [hz,mul_zero]

theorem gain_neg (hr : Represented G.D G.E g) (x : Vec V) :
    g (-x) = -g x := by
  obtain ⟨a,ha⟩ := hr
  simp only [ha,dot,Ends.B,Pi.neg_apply,neg_sub_neg,mul_sub,Finset.sum_sub_distrib,neg_sub]

theorem tv_neg (G : Net ι V) (x : Vec V) : G.tv (-x) = G.tv x := by
  simp only [tv,norm,Ends.B,Pi.neg_apply,neg_sub_neg,abs_sub_comm (x (G.D.head _))]

theorem Oracle.weaken {k k' : ℝ} {q : Query (Vec V)} (h : G.Oracle g k q)
    (hp : G.pos) (hk : k ≤ k') : G.Oracle g k' q :=
  ⟨⟨h.price.upper,fun z => (h.price.approx z).trans
    (mul_le_mul_of_nonneg_right hk (hp.R z))⟩,
   ⟨h.cut.pos,h.cut.nonneg,h.cut.upper,fun z => (h.cut.approx z).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk h.cut.nonneg) (hp.tv z))⟩⟩

def bottom (o : KernelOut ℝ) : Query (Vec ℕ) :=
  ⟨K.val o.1,o.2.1,K.val o.2.2.1,o.2.2.2.2⟩

theorem bottom_spec {A : Encoding ι} {E : Finset ι} {a : Charges ℝ} {k : ℝ} {o : KernelOut ℝ}
    (h : Guarantee A E a k o) :
    (Net.mk E A.ends A.w A.c).Oracle (charge a) k (bottom o) :=
  ⟨⟨h.res.le,h.price⟩,⟨h.pos,h.nonneg.trans_eq h.numerator.symm,h.tv,fun z => by
    simp only [bottom,h.numerator]
    exact h.cut z⟩⟩

end Net

variable {κ : Type} {E : Finset ι} {F : Finset κ} {w : Vec ι} {t : Vec κ}

def applyRow (F : Finset κ) (A : ι → Vec κ) (x : Vec κ) : Vec ι :=
  fun e => ∑ f ∈ F, A e f * x f

def adjoint (E : Finset ι) (A : ι → Vec κ) (y : Vec ι) : Vec κ :=
  fun f => ∑ e ∈ E, y e * A e f

theorem adjoint_dot (E : Finset ι) (F : Finset κ) (A : ι → Vec κ) (x : Vec κ) (y : Vec ι) :
    dot E y (applyRow F A x) = dot F (adjoint E A y) x := by
  simp only [dot,applyRow,adjoint,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

def Columns (E : Finset ι) (w : Vec ι) (F : Finset κ) (t : Vec κ) (A : ι → Vec κ) :=
  ∀ f ∈ F, norm E w (fun e => A e f) ≤ t f

/-- Total load before cancellations, per parent edge. -/
def loads (F : Finset κ) (A : ι → Vec κ) (x : Vec κ) : Vec ι :=
  fun e => ∑ f ∈ F, |A e f| * |x f|

theorem row_abs (F : Finset κ) (A : ι → Vec κ) (x : Vec κ) (e : ι) :
    |applyRow F A x e| ≤ loads F A x e := by
  simpa only [applyRow,loads,abs_mul] using
    Finset.abs_sum_le_sum_abs (fun f => A e f * x f) F

variable {A : ι → Vec κ}

theorem Columns.load (h : Columns E w F t A) (x : Vec κ) :
    dot E w (loads F A x) ≤ norm F t x := by
  simp only [dot,loads,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun f hf => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h _ hf) (abs_nonneg _)

theorem Columns.bound (h : Columns E w F t A) (hw : ∀ e ∈ E, 0 ≤ w e) (x : Vec κ) :
    norm E w (applyRow F A x) ≤ norm F t x :=
  le_trans (Finset.sum_le_sum fun _ he =>
    mul_le_mul_of_nonneg_left (row_abs _ _ _ _) (hw _ he)) (h.load x)

theorem norm_congr {x y : Vec ι} (h : ∀ e ∈ E, x e = y e) : norm E w x = norm E w y :=
  Finset.sum_congr rfl fun _ he => by rw [h _ he]

end
end WM.Lift
