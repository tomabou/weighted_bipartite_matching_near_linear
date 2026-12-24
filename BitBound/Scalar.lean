import BitBound.Cells
namespace WM.Bits.Atom
open Machine Grade
noncomputable section

variable {w : Window} {i o : Grade} {A : Type} [Data A] {x y : ℝ}

private theorem literal {B : Type} [Data B] {f : A → B}
    (a : Op ℝ f) (i : Grade) (s : ℝ) (h : ∀ x, a.scalars x = [s])
    (hs : ∀ w, Fits w cap s) (hf : ∀ w x, ok w bot (f x)) : Safe (.atom a) i bot := by
  intro w x _
  simp only [Code.run,Op.eval_eq,Code.trace,h]
  exact ⟨w,⟨.refl _,Nat.le_add_right _ _,by simpa using hs w⟩,hf w x⟩

theorem zeroI {A : Type} [Data A] (i : Grade) : Safe (.atom (.zeroI (A:=A))) i bot :=
  literal _ _ 0 (fun _ => rfl) (fun _ => .zero ..) fun w _ => by
    change Fits w _ ((0:ℕ):ℝ); rw [Nat.cast_zero]; exact .zero ..
theorem oneI {A : Type} [Data A] (i : Grade) : Safe (.atom (.oneI (A:=A))) i bot :=
  literal _ _ 1 (fun _ => rfl) (fun _ => .one ..) fun w _ => by
    change Fits w _ ((1:ℕ):ℝ); rw [Nat.cast_one]; exact .one ..
theorem zero {A : Type} [Data A] (i : Grade) : Safe (.atom (.zero (A:=A))) i bot :=
  literal _ _ 0 (fun _ => rfl) (fun _ => .zero ..) (fun _ _ => Fits.zero ..)
theorem one {A : Type} [Data A] (i : Grade) : Safe (.atom (.one (A:=A))) i bot :=
  literal _ _ 1 (fun _ => rfl) (fun _ => .one ..) (fun _ _ => Fits.one ..)

private theorem compare {f : A × A → Bool} (a : Op ℝ f) (i : Grade) (cast : A → ℝ)
    (h : ∀ w g x, ok w g x → Fits w g.rank (cast x))
    (e : ∀ x, a.scalars x = [cast x.1,cast x.2]) : Safe (.atom a) i bot := by
  intro w x hx
  simp only [Code.run,Code.trace,e]
  refine ⟨w, ⟨.refl _,Nat.le_add_right _ _,?_⟩,trivial⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨(h _ _ _ hx.1).up i.left.bounded,(h _ _ _ hx.2).up i.right.bounded⟩

theorem leI (i : Grade) : Safe (.atom .leI) i bot :=
  compare _ _ Nat.cast (fun _ _ _ h => h) (fun _ => rfl)
theorem eqI (i : Grade) : Safe (.atom .eqI) i bot :=
  compare _ _ Nat.cast (fun _ _ _ h => h) (fun _ => rfl)
theorem le (i : Grade) : Safe (.atom .le) i bot :=
  compare _ _ id (fun _ _ _ h => h) (fun _ => rfl)

private theorem arith {f : A × A → A} (a : Op ℝ f) (i o : Grade) (cast : A → ℝ)
    (h : ∀ w g x, ok w g x ↔ Fits w g.rank (cast x))
    (e : ∀ x, a.scalars x = [cast x.1,cast x.2,cast (f x)])
    (hs : 1≤a.steps)
    (hf : ∀ w x y, Fits w i.left.rank (cast x) → Fits w i.right.rank (cast y) →
        Step w o.rank (cast (f (x,y)))) : Safe (.atom a) i o := by
  rintro w ⟨x,y⟩ hx
  have hl := (h w i.left x).mp hx.1
  have hr := (h w i.right y).mp hx.2
  obtain ⟨v,hv,ht,ho⟩ := hf w x y hl hr
  simp only [Code.run,Op.eval_eq,Code.trace,e]
  refine ⟨v, ⟨hv,ht.trans (Nat.add_le_add_left hs _),?_⟩,(h ..).mpr ho⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨hl.lift hv i.left.bounded,hr.lift hv i.right.bounded,ho.up o.bounded⟩

def additive (i o : Grade) := decide (i.left.rank ≤ o.rank ∧ i.right.rank ≤ o.rank)
def product (i o : Grade) := decide ((i.left.rank ≤ o.rank ∧ i.right.rank < o.rank) ∨
                                     (i.left.rank < o.rank ∧ i.right.rank ≤ o.rank))
def divide (i o : Grade) := decide (i.left.rank ≤ o.rank ∧ i.right.rank < o.rank)

private theorem prodStep (e : product i o=true)
    (a : Fits w i.left.rank x) (b : Fits w i.right.rank y) : Step w o.rank (x*y) := by
  rcases of_decide_eq_true e with h|h
  · exact (a.up h.1).mul b h.2
  · rw [mul_comm]; exact (b.up h.2).mul a h.1

theorem plus (i o : Grade) (e : additive i o=true) : Safe (.atom .plus) i o := by
  obtain ⟨l,r⟩ := of_decide_eq_true e
  exact arith _ _ _ id (fun _ _ _ => Iff.rfl) (fun _ => rfl) le_rfl
    (fun _ _ _ a b => (a.up l).add (b.up r))
theorem minus (i o : Grade) (e : additive i o=true) : Safe (.atom .minus) i o := by
  obtain ⟨l,r⟩ := of_decide_eq_true e
  exact arith _ _ _ id (fun _ _ _ => Iff.rfl) (fun _ => rfl) le_rfl
    (fun _ _ _ a b => (a.up l).sub (b.up r))
theorem times (i o : Grade) (e : product i o=true) : Safe (.atom .times) i o :=
  arith _ _ _ id (fun _ _ _ => Iff.rfl) (fun _ => rfl) le_rfl (fun _ _ _ a b => prodStep e a b)
theorem quotient (h : ∀ x : ℝ, x/0=0) (i o : Grade) (e : divide i o=true) :
    Safe (.atom (.quotient h)) i o := by
  obtain ⟨l,r⟩ := of_decide_eq_true e
  exact arith _ _ _ id (fun _ _ _ => Iff.rfl) (fun _ => rfl) (by change 1≤2; decide)
    (fun _ _ _ a b => (a.up l).div b r)

theorem plusI (i o : Grade) (e : additive i o=true) : Safe (.atom .plusI) i o := by
  obtain ⟨l,r⟩ := of_decide_eq_true e
  apply arith _ _ _ Nat.cast (fun _ _ _ => Iff.rfl) (fun _ => rfl) le_rfl
  intro w x y a b
  rw [Nat.cast_add]
  exact (a.up l).add (b.up r)
theorem minusI (i o : Grade) (e : additive i o=true) : Safe (.atom .minusI) i o := by
  obtain ⟨l,_⟩ := of_decide_eq_true e
  exact arith _ _ _ Nat.cast (fun _ _ _ => Iff.rfl) (fun _ => rfl) le_rfl
    (fun _ x y a _ => ((a.up l).smaller (Nat.sub_le x y)).now)
theorem mulI (i o : Grade) (e : product i o=true) : Safe (.atom .mulI) i o := by
  apply arith _ _ _ Nat.cast (fun _ _ _ => Iff.rfl) (fun _ => rfl) le_rfl
  intro w x y a b
  rw [Nat.cast_mul]
  exact prodStep e a b
theorem divI (i : Grade) : Safe (.atom .divI) i i.left :=
  arith _ _ _ Nat.cast (fun _ _ _ => Iff.rfl) (fun _ => rfl) (by decide)
    (fun _ x y a _ => (a.smaller (Nat.div_le_self x y)).now)
end
end WM.Bits.Atom
