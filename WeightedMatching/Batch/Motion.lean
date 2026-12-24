import WeightedMatching.Batch.Trace
import WeightedMatching.Lift.Cut

/-! Accounting for all signed contributions, before cancellation. In a
field the fixed residual can be a scalar label on a wire. Its common
input is η/Γ. This avoids approximating or inspecting digits of weights. -/
namespace WM.Batch
open Scale Tree Lift
noncomputable section

variable {ι V κ U : Type}

abbrev Signal (ι : Type) := ι → Tick

def linear (F : Finset κ) (P : ι → Vec κ) (t : Signal κ) : Signal ι :=
  fun e => Tick.total F fun i => Tick.mul (P e i) (t i)

def point (x : Vec ι) : Signal ι := fun e => Tick.single (x e)
def times (a : ℝ) (d : Signal ι) : Signal ι := fun e => Tick.mul a (d e)
def merge (d t : Signal ι) : Signal ι := fun e => (d e).plus (t e)

structure Motion (G : Net ι V) (x : Vec ι) (r : ℝ) (d : Signal ι) : Prop where
  good : ∀ e ∈ G.E, (d e).Good
  val : ∀ e ∈ G.E, (d e).net = x e
  spent : dot G.E G.w (fun e => (d e).mass) ≤ r

namespace Motion

variable {G : Net ι V} {H : Net κ U} {x y : Vec ι} {r s : ℝ} {d t : Signal ι}

theorem direct (h : norm G.E G.w x ≤ r) : Motion G x r (point x) :=
  ⟨fun _ _ => Tick.good_single _,fun _ _ => rfl,h⟩

theorem scale (h : Motion G x r d) (a : ℝ) :
    Motion G (fun e => a*x e) (|a| * r) (times a d) := by
  refine ⟨fun _ he => (h.good _ he).scale a,fun _ he => congrArg (a * ·) (h.val _ he),?_⟩
  change dot G.E G.w (fun e => |a| * (d e).mass) ≤ _
  rw [dot_scale _ _ (fun e => (d e).mass)]
  exact mul_le_mul_of_nonneg_left h.spent (abs_nonneg _)

theorem add (h : Motion G x r d) (ht : Motion G y s t) :
    Motion G (fun e => x e + y e) (r+s) (merge d t) := by
  refine ⟨fun _ he => (h.good _ he).add (ht.good _ he),
    fun _ he => congrArg₂ (·+·) (h.val _ he) (ht.val _ he),?_⟩
  simp only [merge,Tick.plus,dot,mul_add,Finset.sum_add_distrib]
  exact add_le_add h.spent ht.spent

theorem agree (h : Motion G x r d) (he : ∀ e ∈ G.E, x e = y e) : Motion G y r d :=
  ⟨h.good,fun _ hm => (h.val _ hm).trans (he _ hm),h.spent⟩

theorem post {P : ι → Vec κ} (hp : Columns G.E G.w H.E H.w P)
    {y : Vec κ} {t : Signal κ} (h : Motion H y r t) :
    Motion G (applyRow H.E P y) r (linear H.E P t) := by
  refine ⟨fun _ _ => Tick.good_total fun _ hi => (h.good _ hi).scale _,
    fun _ _ => Finset.sum_congr rfl fun _ hi => congrArg (_ * ·) (h.val _ hi),?_⟩
  apply le_trans _ h.spent
  simp only [linear,Tick.total,Tick.mul,dot,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun f hf => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hp _ hf) (h.good _ hf).nn

theorem normalize (h : Motion G x r d) {a : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    Motion G (fun e => (a/r)*x e) a (times (a/r) d) := by
  simpa only [abs_of_nonneg (div_nonneg ha hr.le),div_mul_cancel₀ _ hr.ne'] using h.scale (a/r)

theorem normalize_neg (h : Motion G x r d) {a : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    Motion G (fun e => -(a/r)*x e) a (times (-(a/r)) d) := by
  simpa only [abs_neg,abs_of_nonneg (div_nonneg ha hr.le),div_mul_cancel₀ _ hr.ne']
    using h.scale (-(a/r))

end Motion

namespace Level

variable {T : Diagram ι V U} {χ A : ℝ} {q : Vec U} {r : ℝ} {d : Signal (U ⊕ ι)}

def send [DecidableEq ι] (T : Diagram ι V U) : Signal (U ⊕ ι) → Signal ι :=
  linear T.child.E T.P

theorem price [DecidableEq ι] (h : T.Valid χ A) (ht : Motion T.child (T.child.res q) r d) :
    Motion T.G (T.G.res (T.liftPrice q)) (T.fixed + r) (merge (point T.r₀) (send T d)) :=
  ((Motion.direct (G := T.G) h.fixed_load).add (Motion.post (G := T.G) h.cap_P ht)).agree
    (fun _ he => (h.residual _ he).symm)

theorem cut [DecidableEq ι] (h : T.Valid χ A) (ht : Motion T.child (T.child.D.B q) r d) :
    Motion T.G (T.G.D.B (T.up q)) r (send T d) :=
  (Motion.post (G := T.G) h.cap_P ht).agree (fun _ he => (h.BL _ he).symm)

def relay [DecidableEq ι] (T : Diagram ι V U) (p : Vec V) : Vec ι :=
  fun e => if e ∈ T.H then T.G.D.B p e else 0

theorem relay_norm [DecidableEq ι] (h : T.Valid χ A) (z : Vec V) :
    norm T.G.E T.G.w (relay T z) = norm T.H T.G.w (T.G.D.B z) := by
  rw [h.uniform,norm_congr (x := relay T z) (y := T.G.D.B z) (E := T.H)
    (fun _ he => if_pos he)]
  rw [show norm T.F T.G.w (relay T z) = 0 from Finset.sum_eq_zero fun _ he => by
    simp only [relay,if_neg (h.noH he),abs_zero,mul_zero],add_zero]

/-- A local direction is dispatched to the two relays separately. -/
theorem local_motion [DecidableEq ι] (h : T.Valid χ A) {i : U} (hi : i ∈ T.nodes) :
    Motion T.G (T.G.D.B (T.localDir i)) (T.J i)
      (merge (point (relay T (T.cur i))) (times (-1) (point (relay T (T.saved i))))) := by
  have hc := Motion.direct (G := T.G) (h := (relay_norm h (T.cur i)).le)
  have hs := (Motion.direct (G := T.G) (h := (relay_norm h (T.saved i)).le.trans (h.cap i hi))).scale (-1)
  rw [abs_neg,abs_one,one_mul] at hs
  apply (hc.add hs).agree
  intro e he
  rw [h.cover] at he
  rcases Finset.mem_disjUnion.mp he with he | he
  · simp only [relay,if_pos he,Diagram.localDir,Ends.B,Pi.sub_apply]
    ring
  · simp only [h.mark_local hi he,relay,if_neg (h.noH he),mul_zero,add_zero]

end Level
end
end WM.Batch
