import WeightedMatching.Repeat

namespace WM.Machine
variable {W Γ A B : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

theorem runLoop_inv (f : A → Run (Sum A B)) (P : ℕ → A → Prop) (k i n : ℕ) (x : A)
    (hx : P i x) (h : ∀ j, i ≤ j → j < i+n → ∀ a, P j a →
      (f a).time ≤ k ∧ ∀ b, (f a).val = .inl b → P (j+1) b) :
    (runLoop f n x).time ≤ (6+k)*n+2 := by
  induction n generalizing i x with
  | zero => simp [runLoop]
  | succ n ih =>
    obtain ⟨ht,hp⟩ := h i le_rfl (by omega) x hx
    simp only [runLoop,Nat.mul_succ]
    cases he : (f x).val with
    | inr b => simp only; omega
    | inl b =>
      have := ih (i+1) b (hp b he) (fun j hj hj' => h j (by omega) (by omega))
      simp only
      omega

theorem Code.loop_inv {n : Γ → ℕ} {z : Γ → A} {f : Γ × A → Sum A B}
    (fuel : Code W n) (init : Code W z) (body : Code W f) (x : Γ) (k : ℕ)
    (P : ℕ → A → Prop) (hz : P 0 (z x))
    (h : ∀ j < n x, ∀ a, P j a → body.time (x,a) ≤ k ∧ ∀ b, f (x,a) = .inl b → P (j+1) b) :
    (loop fuel init body).time x ≤ fuel.time x + init.time x + (6+k)*n x+3 := by
  simp only [time,run,value]
  have hh := runLoop_inv (fun a => body.run (x,a)) P k 0 (n x) (z x) hz (by
    intro j _ hj a ha
    simp only [Nat.zero_add] at hj
    simp only [value]
    exact h j hj a ha)
  omega

end WM.Machine
