import WeightedMatching.RAM.Semantics

/-! Hoare-style composition for loops with amortized charges.
The proof resource is a bound on the actual run. It is never inspected
by any code and cannot replace the operational time. -/
namespace WM.Machine

variable {A B : Type}

private theorem loop_induct (p : A → Run (A ⊕ B))
    (I : A → ℕ → ℕ → Prop) (Q : B → Prop)
    (h : ∀ a n k, I a n k →
      0 < n ∧ 6+(p a).time ≤ k ∧
      (∀ b, (p a).val = .inl b → I b (n-1) (k-(6+(p a).time))) ∧
      (∀ b, (p a).val = .inr b → Q b))
    (n : ℕ) (a : A) (k : ℕ) (hi : I a n k) :
    (∃ b, (runLoop p n a).val = .inr b ∧ Q b) ∧ (runLoop p n a).time ≤ k := by
  induction n generalizing a k with
  | zero => exact False.elim (lt_irrefl _ (h _ _ _ hi).1)
  | succ n ih =>
    obtain ⟨_,hc,hn,hq⟩ := h _ _ _ hi
    rw [runLoop]
    cases he : (p a).val with
    | inl b =>
      obtain ⟨hr,ht⟩ := ih _ _ (hn b he)
      exact ⟨hr,by dsimp only; omega⟩
    | inr b => exact ⟨⟨b,rfl,hq b he⟩,hc⟩

namespace Cmd
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {σ Γ : Type}

theorem loop_spec {n : Γ → ℕ} {z : Γ → A} {d : Effect σ (Γ × A) (A ⊕ B)}
    (fuel : Code W n) (init : Code W z) (body : Cmd W d) (x : Γ) (s : σ)
    (I : A → σ → ℕ → ℕ → Prop) (Q : B → σ → Prop) (k : ℕ)
    (hi : I (z x) s (n x) k)
    (h : ∀ a t n c, I a t n c →
      let r := d (x,a) t
      let w := 14+body.time (x,a) t
      0 < n ∧ w ≤ c ∧
      (∀ b, r.1 = .inl b → I b r.2 (n-1) (c-w)) ∧
      (∀ b, r.1 = .inr b → Q b r.2)) :
    (∃ b t, effLoop n z d x s = (.inr b,t) ∧ Q b t) ∧
    (loop fuel init body).time x s ≤ fuel.time x + init.time x + k + 7 := by
  let p := fun (a : A × σ) =>
    let u := body.run (x,a.1) a.2
    (⟨nextState u.val,u.time+8⟩ : Run ((A × σ) ⊕ (B × σ)))
  have hp (a : A × σ) : (p a).val = nextState (d (x,a.1) a.2) :=
    congrArg nextState (value body _ _)
  have ht (a : A × σ) : 6+(p a).time = 14+body.time (x,a.1) a.2 := by
    simp only [p,time]
    omega
  have hh : ∀ a n c, I a.1 a.2 n c →
      0 < n ∧ 6+(p a).time ≤ c ∧
      (∀ b, (p a).val = .inl b → I b.1 b.2 (n-1) (c-(6+(p a).time))) ∧
      (∀ b, (p a).val = .inr b → Q b.1 b.2) := by
    intro a n c hi
    rw [hp,ht]
    obtain ⟨hn,hc,hi',hq⟩ := h _ _ _ _ hi
    refine ⟨hn,hc,?_,?_⟩
    · intro b hb
      unfold nextState at hb
      cases he : (d (x,a.1) a.2).1 with
      | inl t =>
        rw [he] at hb
        rw [← Sum.inl.inj hb]
        exact hi' t he
      | inr t => simp only [he,Sum.elim,reduceCtorEq] at hb
    · intro b hb
      unfold nextState at hb
      cases he : (d (x,a.1) a.2).1 with
      | inl t => simp only [he,Sum.elim,reduceCtorEq] at hb
      | inr t =>
        rw [he] at hb
        rw [← Sum.inr.inj hb]
        exact hq t he
  obtain ⟨⟨b,hr,hq⟩,hT⟩ := loop_induct p (fun a => I a.1 a.2)
    (fun a => Q a.1 a.2) hh (n x) (z x,s) k hi
  rw [runLoop_val _ _ hp] at hr
  refine ⟨⟨b.1,b.2,?_,hq⟩,?_⟩
  · unfold effLoop
    rw [hr]
    rfl
  · simp only [time,Code.time,run,Code.value]
    exact Nat.add_le_add_right (Nat.add_le_add_left hT _) _

end Cmd
end WM.Machine
