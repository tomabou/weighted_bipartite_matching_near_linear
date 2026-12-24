import WeightedMatching.Semantics

/-! A bounded loop with an actual early exit. The counter need only
dominate a decreasing rank. Time is charged to credit, and the last
step may additionally spend an amount certified by the output. -/
namespace WM.Machine.Code

variable {W Γ A B : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {n : Γ → ℕ} {z : Γ → A} {f : Γ × A → Sum A B}

def Continues (P : A → Prop) (Q : B → Prop) (rank pay : A → ℕ) (due fee : B → ℕ)
    (x : A) (t : ℕ) (o : Sum A B) :=
  o.elim (fun y => P y ∧ rank y < rank x ∧ t+6+pay y ≤ pay x)
    (fun y => Q y ∧ t+6+due y ≤ pay x+fee y)

theorem loop_result (fuel : Code W n) (init : Code W z) (body : Code W f) (x : Γ)
    (P : A → Prop) (Q : B → Prop) (rank pay : A → ℕ) (due fee : B → ℕ)
    (hz : P (z x)) (hn : rank (z x) < n x)
    (h : ∀ a, P a → Continues P Q rank pay due fee a (body.time (x,a)) (f (x,a))) :
    ∃ b, iterate (fun a => f (x,a)) (n x) (z x) = .inr b ∧ Q b ∧
      (loop fuel init body).time x + due b ≤ fuel.time x+init.time x+1+pay (z x)+fee b := by
  have aux : ∀ k a, P a → rank a < k →
      ∃ b, iterate (fun a => f (x,a)) k a = .inr b ∧ Q b ∧
      (runLoop (fun a => body.run (x,a)) k a).time + due b ≤ pay a + fee b := by
    intro k
    induction k with
    | zero => intro a _ hx; omega
    | succ k ih =>
      intro a ha hr
      have hs := h a ha
      simp only [iterate,runLoop,value]
      cases he : f (x,a) with
      | inr b =>
        rw [he] at hs
        exact ⟨b,rfl,hs.1,by dsimp only; rw [Nat.add_comm 6]; exact hs.2⟩
      | inl a' =>
        rw [he] at hs
        obtain ⟨hb,hh,ht⟩ := hs
        obtain ⟨b,he',hq,hc⟩ := ih a' hb (by omega)
        refine ⟨b,he',hq,?_⟩
        dsimp only; unfold time at ht; omega
  obtain ⟨b,he,hq,ht⟩ := aux (n x) (z x) hz hn
  refine ⟨b,he,hq,?_⟩
  simp only [time,run,value]; omega

end WM.Machine.Code
