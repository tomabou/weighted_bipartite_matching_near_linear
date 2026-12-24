import WeightedMatching.Combinators

/-! Scans whose accumulator grows, and a derived right-to-left pass. -/
namespace WM.Machine

variable {W Γ A B : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

theorem runScan_inv (f : B → A → Run B) (l : List A) (z : B) (k : ℕ)
    (P : ℕ → B → Prop) (i : ℕ) (h₀ : P i z)
    (h : ∀ a ∈ l, ∀ n, i ≤ n → n < i + l.length →
        ∀ t, P n t → (f t a).time ≤ k ∧ P (n+1) (f t a).val) :
    (runScan f l z).time ≤ (6+k)*l.length+1 := by
  induction l generalizing i z with
  | nil => simp [runScan]
  | cons a l ih =>
    obtain ⟨ht,hp⟩ := h a List.mem_cons_self i le_rfl (by simp) z h₀
    have rest := ih (f z a).val (i+1) hp (by
      intro a' ha' n hn hn'
      exact h a' (List.mem_cons_of_mem _ ha') n (by omega) (by simp only [List.length_cons]; omega))
    simp only [runScan, List.length_cons, Nat.mul_succ]
    omega

namespace Code

variable {l : Γ → List A} {z : Γ → B} {f : Γ × B × A → B}

theorem scan_inv (ls : Code W l) (init : Code W z) (body : Code W f) (x : Γ) (k : ℕ)
    (P : ℕ → B → Prop) (h₀ : P 0 (z x))
    (h : ∀ a ∈ l x, ∀ n < (l x).length, ∀ t, P n t →
      body.time (x,t,a) ≤ k ∧ P (n+1) (f (x,t,a))) :
    (scan ls init body).time x ≤ ls.time x + init.time x + (6+k)*(l x).length+2 := by
  simp only [time,run,value]
  have hb := runScan_inv (fun t a => body.run (x,t,a)) (l x) (z x) k P 0 h₀ (by
    intro a ha n _ hn t ht
    simp only [Nat.zero_add] at hn
    simp only [value]
    exact h a ha n hn t ht)
  omega

def backward (ls : Code W l) (init : Code W z) (body : Code W f) :
    Code W (fun x => (l x).foldr (fun a b => f (x,b,a)) (z x)) :=
  (ls.rev.scan init body).castFun (fun _ => List.foldl_reverse)

theorem backward_inv (ls : Code W l) (init : Code W z) (body : Code W f) (x : Γ) (k : ℕ)
    (P : ℕ → B → Prop) (h₀ : P 0 (z x))
    (h : ∀ a ∈ l x, ∀ n < (l x).length, ∀ t, P n t →
      body.time (x,t,a) ≤ k ∧ P (n+1) (f (x,t,a))) :
    (backward ls init body).time x ≤ ls.time x + init.time x + (25+k)*(l x).length+5 := by
  unfold backward
  rw [time_castFun]
  apply le_trans (scan_inv _ _ _ _ k P h₀ ?_)
  · have := rev_le ls x
    simp only [List.length_reverse,Nat.add_mul]
    omega
  · simpa only [List.mem_reverse,List.length_reverse] using h

theorem backward_le (ls : Code W l) (init : Code W z) (body : Code W f) (x : Γ) (k : ℕ)
    (h : ∀ a ∈ l x, ∀ t, body.time (x,t,a) ≤ k) :
    (backward ls init body).time x ≤ ls.time x + init.time x + (25+k)*(l x).length+5 :=
  backward_inv _ _ _ _ k (fun _ _ => True) trivial
    (fun a ha _ _ t _ => ⟨h a ha t,trivial⟩)

end Code
end WM.Machine
