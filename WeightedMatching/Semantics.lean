import WeightedMatching.Code

namespace WM.Machine

variable {Γ A B C W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

theorem runScan_val (f : B → A → Run B) (g : B → A → B) (h : ∀ b a, (f b a).val = g b a)
    (l : List A) (b : B) : (runScan f l b).val = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp only [runScan, ih, h, List.foldl_cons]

theorem runLoop_val (f : A → Run (Sum A B)) (g : A → Sum A B) (h : ∀ a, (f a).val = g a)
    (n : ℕ) (a : A) : (runLoop f n a).val = iterate g n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [runLoop, iterate, h]
    cases g a with
    | inl => exact ih _
    | inr => rfl

namespace Code

variable {f : Γ → A} {g : Γ → B}

/-- The single run computes the claimed mathematical function. -/
@[simp] theorem value (p : Code W f) (x : Γ) : (p.run x).val = f x := by
  induction p with
  | atom a => exact Op.eval_eq a _
  | pair a b i j => simp only [run, i, j]
  | seq a b i j => simp only [run, i, j]
  | branch t a b k i j =>
    simp only [run, k]
    split <;> simp only [i, j]
  | caseOpt t a b k i j =>
    simp only [run, k]
    split <;> simp_all only [Option.elim]
  | inl p ih => simp only [run, ih]
  | inr p ih => simp only [run, ih]
  | caseSum t a b k i j =>
    simp only [run, k]
    split <;> simp_all only [Sum.elim]
  | scan ls z body i j h =>
    simp only [run, i, j]
    exact runScan_val _ _ (fun _ _ => h _) _ _
  | loop n z body i j h =>
    simp only [run, i, j]
    exact runLoop_val _ _ (fun _ => h _) _ _

/-- Time is always a projection of execution. -/
def time (p : Code W f) (x : Γ) := (p.run x).time

@[simp] theorem time_atom (a : Op W f) (x : Γ) : (atom a).time x = a.steps := rfl
@[simp] theorem time_pair (p : Code W f) (q : Code W g) (x : Γ) :
    (p.pair q).time x = p.time x + q.time x + 1 := by simp only [time, run]
@[simp] theorem time_seq {k : A → B} (p : Code W f) (q : Code W k) (x : Γ) :
    (p.seq q).time x = p.time x + q.time (f x) + 1 := by simp only [time, run, value]
@[simp] theorem time_inl (p : Code W f) (x : Γ) :
    (p.inl (B := B)).time x = p.time x + 1 := by simp only [time, run]
@[simp] theorem time_inr (p : Code W g) (x : Γ) :
    (p.inr (A := A)).time x = p.time x + 1 := by simp only [time, run]

theorem time_branch {c : Γ → Bool} {f g : Γ → A} (t : Code W c)
    (p : Code W f) (q : Code W g) (x : Γ) :
    (branch t p q).time x = t.time x + (if c x then p.time x else q.time x) + 1 := by
  simp only [time, run, value]
  split <;> rfl

theorem time_caseOpt {c : Γ → Option A} {k : Γ × A → B} (t : Code W c)
    (n : Code W g) (s : Code W k) (x : Γ) :
    (caseOpt t n s).time x = t.time x + (c x).elim (n.time x) (fun a => s.time (x,a)) + 3 := by
  simp only [time, run, value]
  cases c x <;> rfl

theorem time_caseSum {t : Γ → Sum A B} {u : Γ × A → C} {v : Γ × B → C}
    (s : Code W t) (p : Code W u) (q : Code W v) (x : Γ) :
    (caseSum s p q).time x =
      s.time x + (t x).elim (fun a => p.time (x,a)) (fun b => q.time (x,b)) + 3 := by
  simp only [time, run, value]
  cases t x <;> rfl

end Code

theorem runScan_le (f : B → A → Run B) (l : List A) (b : B) (k : ℕ)
    (h : ∀ a ∈ l, ∀ t, (f t a).time ≤ k) :
    (runScan f l b).time ≤ (6 + k) * l.length + 1 := by
  induction l generalizing b with
  | nil => simp [runScan]
  | cons a l ih =>
    have h₁ := h a List.mem_cons_self b
    have h₂ := ih (f b a).val (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [runScan, List.length_cons, Nat.mul_succ]
    omega

theorem Code.scan_le {l : Γ → List A} {z : Γ → B} {f : Γ × B × A → B}
    (ls : Code W l) (init : Code W z) (body : Code W f) (x : Γ) (k : ℕ)
    (h : ∀ a ∈ l x, ∀ t, body.time (x,t,a) ≤ k) :
    (scan ls init body).time x ≤ ls.time x + init.time x + (6 + k) * (l x).length + 2 := by
  simp only [time, run, value]
  have hh := runScan_le (fun t a => body.run (x,t,a)) (l x) (z x) k h
  omega

theorem runLoop_le (f : A → Run (Sum A B)) (P : A → Prop) (k : ℕ)
    (h : ∀ x, P x → (f x).time ≤ k ∧ ∀ y, (f x).val = .inl y → P y)
    (n : ℕ) (x : A) (hx : P x) :
    (runLoop f n x).time ≤ (6 + k) * n + 2 := by
  induction n generalizing x with
  | zero => simp [runLoop]
  | succ n ih =>
    obtain ⟨ht, hi⟩ := h x hx
    simp only [runLoop, Nat.mul_succ]
    cases he : (f x).val with
    | inl y =>
      have := ih y (hi y he)
      simp only
      omega
    | inr y => simp only; omega

theorem Code.loop_le {n : Γ → ℕ} {z : Γ → A} {f : Γ × A → Sum A B}
    (fuel : Code W n) (init : Code W z) (body : Code W f) (x : Γ)
    (P : A → Prop) (k : ℕ) (hz : P (z x))
    (h : ∀ a, P a → body.time (x,a) ≤ k ∧ ∀ b, f (x,a) = .inl b → P b) :
    (loop fuel init body).time x ≤ fuel.time x + init.time x + (6 + k) * n x + 3 := by
  simp only [time, run, value]
  have hh := runLoop_le (fun a => body.run (x,a)) P k
    (fun a ha => ⟨(h a ha).1, fun b he => (h a ha).2 b (by simpa only [value] using he)⟩)
    (n x) (z x) hz
  omega

end WM.Machine
