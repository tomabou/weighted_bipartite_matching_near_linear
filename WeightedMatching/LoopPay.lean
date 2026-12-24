import WeightedMatching.Semantics

namespace WM.Machine
variable {A B Γ W : Type}

theorem runLoop_pay (f : A → Run (Sum A B)) (P : A → Prop) (k : ℕ) (credit : A → ℕ)
    (h : ∀ x, P x → (f x).time + (f x).val.elim credit (fun _ => 0) ≤ k+credit x ∧
      ∀ y, (f x).val = .inl y → P y) (n : ℕ) (x : A) (hx : P x) :
    (runLoop f n x).time ≤ (6+k)*n+credit x+2 := by
  induction n generalizing x with
  | zero => simp [runLoop]
  | succ n ih =>
    obtain ⟨ht,hi⟩ := h x hx
    simp only [runLoop,Nat.mul_succ]
    cases he : (f x).val with
    | inl y =>
      have := ih y (hi y he)
      simp only [he,Sum.elim] at ht ⊢
      omega
    | inr y =>
      simp only [he,Sum.elim] at ht ⊢
      omega

variable [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

theorem Code.loop_pay {n : Γ → ℕ} {z : Γ → A} {f : Γ × A → Sum A B}
    (fuel : Code W n) (init : Code W z) (body : Code W f) (x : Γ)
    (P : A → Prop) (k : ℕ) (credit : A → ℕ) (hz : P (z x))
    (h : ∀ a, P a → body.time (x,a) + (f (x,a)).elim credit (fun _ => 0) ≤ k+credit a ∧
       ∀ b, f (x,a) = .inl b → P b) :
    (loop fuel init body).time x ≤ fuel.time x + init.time x + (6+k)*n x+credit (z x)+3 := by
  simp only [time,run,value]
  have hh := runLoop_pay (fun a => body.run (x,a)) P k credit (by
    simp only [value]; exact h) (n x) (z x) hz
  omega

end WM.Machine
