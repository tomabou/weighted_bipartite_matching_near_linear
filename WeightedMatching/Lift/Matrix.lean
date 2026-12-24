import WeightedMatching.Lift.Diagram

/-! The identities BL = P B' and c = B p₀ + r₀ + P c' of §§4.3–4.4.
P is only a mathematical description of the signs of the wires. -/
namespace WM.Lift.Diagram
open Scale Tree
noncomputable section

variable {ι V U : Type} [DecidableEq ι] (T : Diagram ι V U)

def P (e : ι) : Vec (U ⊕ ι) :=
  Sum.elim (fun i => if e ∈ T.H then T.G.D.B (T.saved i) e else 0)
    (fun f => if e = f then 1 else 0)

def r₀ : Vec ι := fun e => if e ∈ T.H then T.G.res T.base e else 0

def push (x : Vec (U ⊕ ι)) := applyRow T.child.E T.P x

variable {T} {χ A : ℝ}

namespace Valid
variable (h : T.Valid χ A)
include h

omit [DecidableEq ι] in
theorem noF {e : ι} (he : e ∈ T.H) : e ∉ T.F := Finset.disjoint_left.mp h.disj he
omit [DecidableEq ι] in
theorem noH {e : ι} (he : e ∈ T.F) : e ∉ T.H := Finset.disjoint_left.mp h.disj.symm he

theorem push_H (x : Vec (U ⊕ ι)) {e : ι} (he : e ∈ T.H) :
    T.push x e = ∑ i ∈ T.nodes, T.G.D.B (T.saved i) e * x (.inl i) := by
  rw [push,applyRow,show T.child.E = T.tree.disjSum T.F from rfl,Finset.sum_disjSum]
  simp only [P,Sum.elim_inl,Sum.elim_inr,if_pos he,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,if_neg (h.noF he),add_zero]
  exact Finset.sum_subset (Finset.filter_subset _ _)
    (fun i hi ht => by rw [h.saved_zero hi ht he,zero_mul])

theorem push_F (x : Vec (U ⊕ ι)) {e : ι} (he : e ∈ T.F) : T.push x e = x (.inr e) := by
  rw [push,applyRow,show T.child.E = T.tree.disjSum T.F from rfl,Finset.sum_disjSum]
  simp only [P,Sum.elim_inl,Sum.elim_inr,if_neg (h.noH he),ite_mul,one_mul,zero_mul,
    Finset.sum_const_zero,Finset.sum_ite_eq,if_pos he,zero_add]

theorem cap_P : Columns T.G.E T.G.w T.child.E T.child.w T.P := by
  intro f hf
  cases f with
  | inl i =>
    have hi := (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hf)).1
    rw [h.uniform]
    have hs : norm T.H T.G.w (fun e => T.P e (.inl i)) =
        norm T.H T.G.w (T.G.D.B (T.saved i)) :=
      norm_congr fun _ he => if_pos he
    have hz : norm T.F T.G.w (fun e => T.P e (.inl i)) = 0 :=
      Finset.sum_eq_zero fun _ he => by
        simp only [P,Sum.elim_inl,if_neg (h.noH he),abs_zero,mul_zero]
    rw [hs,hz,add_zero]
    exact h.cap _ hi
  | inr e =>
    have he := h.Fsub (Finset.inr_mem_disjSum.mp hf)
    simp only [norm,P,Sum.elim_inr,abs_ite,abs_one,abs_zero,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',if_pos he]
    exact le_rfl

theorem BL (q : Vec U) {e : ι} (he : e ∈ T.G.E) :
    T.G.D.B (T.up q) e = T.push (T.child.D.B q) e := by
  rw [h.cover] at he
  rcases Finset.mem_disjUnion.mp he with he | he
  · rw [h.push_H _ he]
    change _ = ∑ i ∈ T.nodes, T.G.D.B (T.saved i) e * T.diff q i
    simp only [Ends.B,up,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,← mul_sub]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [h.push_F _ he,h.mark_B _ he]
    rfl

theorem residual (q : Vec U) {e : ι} (he : e ∈ T.G.E) :
    T.G.res (T.liftPrice q) e = T.r₀ e + T.push (T.child.res q) e := by
  have hu : T.G.res (T.liftPrice q) e = T.G.res T.base e - T.G.D.B (T.up q) e := by
    simp only [Net.res,Ends.B,liftPrice,Pi.add_apply]
    ring
  rw [hu,h.BL _ he]
  rw [h.cover] at he
  rcases Finset.mem_disjUnion.mp he with he | he
  · rw [h.push_H _ he,h.push_H _ he,r₀,if_pos he]
    change _ = _ + ∑ i ∈ T.nodes, T.G.D.B (T.saved i) e * (0 - T.child.D.B q (.inl i))
    simp only [zero_add,mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]
  · rw [h.push_F _ he,h.push_F _ he,r₀,if_neg (h.noH he),zero_add]
    rfl

theorem represented {g : Vec V → ℝ} (hg : Represented T.G.D T.G.E g) :
    Represented T.child.D T.child.E (T.transpose g) := by
  obtain ⟨a,ha⟩ := hg
  refine ⟨adjoint T.G.E T.P a,fun q => ?_⟩
  rw [transpose,ha,← adjoint_dot]
  exact Finset.sum_congr rfl fun e he => by rw [h.BL q he]; rfl

theorem fixed_load : norm T.G.E T.G.w T.r₀ ≤ T.fixed := by
  rw [h.uniform]
  have he : norm T.H T.G.w T.r₀ = norm T.H T.G.w (T.G.res T.base) :=
    norm_congr fun _ h' => if_pos h'
  have hz : norm T.F T.G.w T.r₀ = 0 := Finset.sum_eq_zero
    (fun _ h' => by simp only [r₀,if_neg (h.noH h'),abs_zero,mul_zero])
  rw [he,hz,add_zero]
  exact h.old

theorem lift_tv (q : Vec U) : T.G.tv (T.up q) ≤ T.child.tv q := by
  rw [Net.tv,norm_congr (fun _ he => h.BL q he)]
  exact h.cap_P.bound (fun _ he => (h.pos _ he).le) _

theorem lift_res (q : Vec U) : T.G.R (T.liftPrice q) ≤ T.fixed + T.child.R q := by
  have hw : ∀ e ∈ T.G.E, 0 ≤ T.G.w e := fun _ he => (h.pos _ he).le
  rw [Net.R,norm_congr (fun _ he => h.residual q he)]
  apply le_trans _ (add_le_add h.fixed_load (h.cap_P.bound hw (T.child.res q)))
  simp only [norm,← Finset.sum_add_distrib,← mul_add]
  exact Finset.sum_le_sum fun _ he => mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw _ he)

end Valid
end
end WM.Lift.Diagram
