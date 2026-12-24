import WeightedMatching.RAM.Semantics

namespace WM.Machine
variable {σ Γ A B : Type}

def Coordinated (R : σ → σ → Prop) (a b : (A ⊕ B) × σ) := a.1=b.1 ∧ R a.2 b.2

theorem loop_equiv (f : A × σ → Run ((A × σ) ⊕ (B × σ)))
    (R : σ → σ → Prop) (P : A → σ → Prop)
    (h : ∀ a s t, R s t → P a s →
      (f (a,s)).time=(f (a,t)).time ∧
      Coordinated R (resultState (f (a,s)).val) (resultState (f (a,t)).val) ∧
      ∀ b v, (f (a,s)).val=.inl (b,v) → P b v)
    (n : ℕ) (a : A) (s t : σ) (hi : R s t) (hp : P a s) :
    (runLoop f n (a,s)).time = (runLoop f n (a,t)).time ∧
      Coordinated R (resultState (runLoop f n (a,s)).val)
        (resultState (runLoop f n (a,t)).val) := by
  induction n generalizing a s t with
  | zero => exact ⟨rfl,rfl,hi⟩
  | succ n ih =>
    obtain ⟨ht,⟨he,hr⟩,hc⟩ := h a s t hi hp
    cases hu : (f (a,s)).val with
    | inl u =>
      obtain ⟨b,v⟩ := u
      cases hv : (f (a,t)).val with
      | inl w =>
        obtain ⟨c,z⟩ := w
        rw [hu,hv] at he hr
        obtain rfl := Sum.inl.inj (show (Sum.inl b : A ⊕ B) = .inl c from he)
        obtain ⟨hk,hd⟩ := ih b _ _ (show R v z from hr) (hc _ _ hu)
        simp only [runLoop,hu,hv,ht,hk]
        exact ⟨trivial,hd⟩
      | inr w => simp [hu,hv,resultState] at he
    | inr u =>
      cases hv : (f (a,t)).val with
      | inl w => simp [hu,hv,resultState] at he
      | inr w =>
        rw [hu,hv] at he hr
        simp only [runLoop,hu,hv,ht]
        exact ⟨trivial,he,hr⟩

namespace Cmd
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

theorem loop_eq {n : Γ → ℕ} {z : Γ → A} {d : Effect σ (Γ × A) (A ⊕ B)}
    (fuel : Code W n) (init : Code W z) (body : Cmd W d)
    (x : Γ) (R : σ → σ → Prop) (P : A → σ → Prop) {s t : σ} (hi : R s t) (hp : P (z x) s)
    (hs : ∀ a s t, R s t → P a s →
       body.time (x,a) s = body.time (x,a) t ∧
       Coordinated R (d (x,a) s) (d (x,a) t) ∧
       ∀ b, (d (x,a) s).1=.inl b → P b (d (x,a) s).2) :
    (loop fuel init body).time x s = (loop fuel init body).time x t ∧
      Coordinated R (effLoop n z d x s) (effLoop n z d x t) := by
  rw [← value (loop fuel init body) x s,← value (loop fuel init body) x t]
  simp only [time,run,Code.value]
  let f (p : A × σ) : Run ((A × σ) ⊕ (B × σ)) :=
    ⟨nextState (body.run (x,p.1) p.2).val,(body.run (x,p.1) p.2).time+8⟩
  have h : ∀ a u v, R u v → P a u →
      (f (a,u)).time=(f (a,v)).time ∧
      Coordinated R (resultState (f (a,u)).val) (resultState (f (a,v)).val) ∧
      ∀ b w, (f (a,u)).val=.inl (b,w) → P b w := by
    intro a u v h p
    obtain ⟨ht,he,hc⟩ := hs a u v h p
    refine ⟨congrArg (·+8) ht,?_,?_⟩
    · simp only [f,value]
      suffices ∀ p : (A ⊕ B) × σ, resultState (nextState p) = p from by
        rw [this,this]; exact he
      rintro ⟨b,w⟩; cases b <;> rfl
    · intro b w
      simp only [f,value]
      cases hu : d (x,a) u with
      | mk r y =>
        rw [hu] at hc
        cases r with
        | inl c =>
          intro hh
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj (show
            (Sum.inl (c,y) : (A × σ) ⊕ (B × σ)) = .inl (b,w) from hh))
          exact hc _ rfl
        | inr c => simp [nextState]
  obtain ⟨ht,he⟩ := loop_equiv f R P h (n x) (z x) s t hi hp
  exact ⟨congrArg (fun k => (fuel.run x).time + (init.run x).time + k + 7) ht,he⟩
end Cmd
end WM.Machine
