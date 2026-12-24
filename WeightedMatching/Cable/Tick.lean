import WeightedMatching.Wire.Fan

/-! Path contributions add componentwise. The unsigned coordinate is
scaled by an absolute value at each link. -/
namespace WM.Batch.Tick
open Finset
noncomputable section

instance : Zero Tick := ⟨Tick.zero⟩
instance : Add Tick := ⟨Tick.plus⟩
instance : AddCommMonoid Tick where
  zero_add t := by change plus Tick.zero t=t; simp [Tick.plus,Tick.zero]
  add_zero t := by change plus t Tick.zero=t; simp [Tick.plus,Tick.zero]
  add_assoc a b c := by change plus (plus a b) c=plus a (plus b c); simp [Tick.plus,add_assoc]
  add_comm a b := by change plus a b=plus b a; simp [Tick.plus,add_comm]
  nsmul := nsmulRec

variable {α : Type}

@[simp] theorem zero_eq : Tick.zero=0 := rfl
@[simp] theorem plus_eq (a b : Tick) : a.plus b=a+b := rfl
@[simp] theorem net_zero : (0:Tick).net=0 := rfl
@[simp] theorem mass_zero : (0:Tick).mass=0 := rfl
@[simp] theorem net_add (a b : Tick) : (a+b).net=a.net+b.net := rfl
@[simp] theorem mass_add (a b : Tick) : (a+b).mass=a.mass+b.mass := rfl
@[simp] theorem single_zero : single 0=0 := by simp [single]; rfl
@[simp] theorem scale_zero (a : ℝ) : mul a 0=0 := by simp [mul]; rfl
@[simp] theorem zero_scale (a : Tick) : mul 0 a=0 := by simp [mul]; rfl
@[simp] theorem one_scale (a : Tick) : mul 1 a=a := by simp [mul]
theorem scale_scale (a b : ℝ) (x : Tick) : mul a (mul b x)=mul (a*b) x := by
  simp [mul,abs_mul,mul_assoc]
theorem scale_comm (a b : ℝ) (x : Tick) : mul a (mul b x)=mul b (mul a x) := by
  rw [scale_scale,scale_scale,mul_comm]
theorem scale_single (a b : ℝ) : mul a (single b)=single (a*b) := by simp [mul,single,abs_mul]
theorem scale_add (a : ℝ) (x y : Tick) : mul a (x+y)=mul a x+mul a y := by
  change _=Tick.plus _ _; simp [Tick.mul,Tick.plus,mul_add]
theorem total_sum (s : Finset α) (f : α → Tick) : total s f=∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [total]; rfl
  | insert x s hx ih =>
    rw [sum_insert hx,← ih]
    change _=Tick.plus _ _
    simp [Tick.plus,Tick.total,hx]
theorem zero_good : Good 0 := good_zero

end
end WM.Batch.Tick
