import WeightedMatching.History
import WeightedMatching.Pay

/-! Cost and state for an exactly counted loop, with an index-dependent
invariant. Charges for independent subproblems add over their input lists. -/
namespace WM.Machine.Code
variable {W Γ A B D : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {n : Γ → ℕ} {z : Γ → A} {f : Γ × A → A}

theorem times_spec (fuel : Code W n) (init : Code W z) (body : Code W f) (x : Γ)
    (P : ℕ → A → Prop) (k : ℕ) (hz : P 0 (z x))
    (h : ∀ i < n x, ∀ a, P i a → P (i+1) (f (x,a)) ∧ body.time (x,a) ≤ k) :
    P (n x) ((fun a => f (x,a))^[n x] (z x)) ∧
    (times fuel init body).time x ≤ fuel.time x + init.time x + (7+k)*n x + 9 := by
  constructor
  · suffices ∀ i ≤ n x, P i ((fun a => f (x,a))^[i] (z x)) from this _ le_rfl
    intro i hi
    induction i with
    | zero => exact hz
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (h i hi _ (ih (by omega))).1
  · unfold times
    rw [time_castFun,time_caseSum,iterate_all]
    simp only [Sum.elim,arg,snd,time_seq,time_atom,WM.Machine.Op.steps]
    have hl := loop_inv fuel init (body.inl (B := A)) x (k+1) P hz (by
      intro i hi a ha
      exact ⟨by rw [time_inl]; exact Nat.add_le_add_right (h i hi a ha).2 1,
        by intro b he; rw [← Sum.inl.inj he]; exact (h i hi a ha).1⟩)
    rw [show 6+(k+1) = 7+k by omega] at hl
    omega

theorem map_charge {l : Γ → List A} {b : Γ × A → B} (ls : Code W l)
    (body : Code W b) (x : Γ) (s : A → List D) (c k : ℕ)
    (h : ∀ a ∈ l x, body.time (x,a) ≤ c + k*(s a).length) :
    (ls.map body).time x ≤ ls.time x + k*((l x).flatMap s).length + (43+c)*(l x).length + 6 := by
  apply le_trans (map_pay _ _ _ _ h)
  have he : ∀ r : List A, (r.map fun a => c+k*(s a).length).sum =
      c*r.length+k*(r.flatMap s).length := by
    intro r
    induction r with
    | nil => simp
    | cons a r ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.flatMap_cons,List.length_append]
      simp only [Nat.mul_add,Nat.mul_one]; omega
  rw [he,Nat.add_mul]; omega

end WM.Machine.Code
