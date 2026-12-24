import BitBound.Commands
namespace WM.Bits.State
open Machine Grade

variable {A B σ : Type} [Data A] [Data B] [Data σ] {w : Window} {a b s : Grade}

theorem pack {x : (A ⊕ B) × σ} (h : ok w ((a.pair b).pair s) x) :
    ok w ((a.pair s).pair (b.pair s)) (nextState x) := by
  obtain ⟨h₁,h₂⟩ := unpack h
  rcases x with ⟨x|x,t⟩
  · change ok w (a.pair b).left x at h₁
    rw [Grade.left_pair] at h₁
    change ok w ((a.pair s).pair (b.pair s)).left (x,t)
    rw [Grade.left_pair]
    exact both h₁ h₂
  · change ok w (a.pair b).right x at h₁
    rw [Grade.right_pair] at h₁
    change ok w ((a.pair s).pair (b.pair s)).right (x,t)
    rw [Grade.right_pair]
    exact both h₁ h₂

theorem unpackState {x : (A × σ) ⊕ (B × σ)}
    (h : ok w ((a.pair s).pair (b.pair s)) x) :
    ok w ((a.pair b).pair s) (resultState x) := by
  rcases x with ⟨x,t⟩|⟨x,t⟩
  · change ok w ((a.pair s).pair (b.pair s)).left (x,t) at h
    rw [Grade.left_pair] at h
    obtain ⟨h₁,h₂⟩ := unpack h
    apply both _ h₂
    change ok w (a.pair b).left x
    rwa [Grade.left_pair]
  · change ok w ((a.pair s).pair (b.pair s)).right (x,t) at h
    rw [Grade.right_pair] at h
    obtain ⟨h₁,h₂⟩ := unpack h
    apply both _ h₂
    change ok w (a.pair b).right x
    rwa [Grade.right_pair]

theorem scan {σ Γ A B : Type} {l : Γ → List A} {z : Γ → B} {f : Effect σ (Γ × B × A) B}
    (ls : Code ℝ l) (init : Code ℝ z) (p : Cmd ℝ f)
    [Data σ] [Data Γ] [Data A] [Data B] (i a b s : Grade)
    (hl : Safe ls i.left a) (hz : Safe init i.left b)
    (hp : SafeM p ((i.left.pair (b.pair a)).pair s) (b.pair s))
    (hs : i.right.sub s=true) : SafeM (.scan ls init p) i (b.pair s) := by
  intro w x t hx
  obtain ⟨u,hu,ha⟩ := hl w x hx.1
  obtain ⟨v,hv,hb⟩ := hz u x (keep hu.later hx.1)
  have hr := hu.join hv
  have ht := keep hr.later (widen hs hx.2)
  have hj : ∀ f, Later v f → ∀ (y : B × σ) (z : A), ok f (b.pair s) y → ok f a z →
      ∃ g, Travel f g ((p.run (x,y.1,z) y.2).time+3) (p.trace (x,y.1,z) y.2) ∧
        ok g (b.pair s) (p.run (x,y.1,z) y.2).val := by
    intro f hf y z hy hz
    obtain ⟨h₁,h₂⟩ := unpack hy
    obtain ⟨g,hg,ht⟩ := hp f _ _ (both (both (keep (hr.later.trans hf) hx.1) (both h₁ hz)) h₂)
    exact ⟨g,hg.more (Nat.le_add_right ..),ht⟩
  obtain ⟨r,he,hy⟩ := Bits.scan
    (fun y z => let e := p.run (x,y.1,z) y.2; ⟨e.val,e.time+3⟩)
    (fun y z => p.trace (x,y.1,z) y.2) _ _ (keep hv.later ha) (both hb ht) hj
  simp only [Cmd.run,Cmd.trace]
  exact ⟨r,hr.plus he _,hy⟩

theorem loop {σ Γ A B : Type} {n : Γ → ℕ} {z : Γ → A} {f : Effect σ (Γ × A) (A ⊕ B)}
    (c : Code ℝ n) (init : Code ℝ z) (p : Cmd ℝ f)
    [Data σ] [Data Γ] [Data A] [Data B] (i a b d s : Grade)
    (hn : Safe c i.left d) (hz : Safe init i.left a)
    (hp : SafeM p ((i.left.pair a).pair s) ((a.pair b).pair s))
    (hs : i.right.sub s=true) : SafeM (.loop c init p) i ((a.pair b).pair s) := by
  intro w x t hx
  obtain ⟨u,hu,hd⟩ := hn w x hx.1
  obtain ⟨v,hv,ha⟩ := hz u x (keep hu.later hx.1)
  have hr := hu.join hv
  have ht := keep hr.later (widen hs hx.2)
  have hj : ∀ f, Later v f → ∀ y : A × σ, ok f (a.pair s) y →
      ∃ g, Travel f g ((p.run (x,y.1) y.2).time+8) (p.trace (x,y.1) y.2) ∧
        ok g ((a.pair s).pair (b.pair s)) (nextState (p.run (x,y.1) y.2).val) := by
    intro f hf y hy
    obtain ⟨h₁,h₂⟩ := unpack hy
    obtain ⟨g,hg,ht⟩ := hp f _ _ (both (both (keep (hr.later.trans hf) hx.1) h₁) h₂)
    exact ⟨g,hg.more (Nat.le_add_right ..),pack ht⟩
  obtain ⟨r,he,hy⟩ := Bits.loop
    (fun y => let e := p.run (x,y.1) y.2; ⟨nextState e.val,e.time+8⟩)
    (fun y => p.trace (x,y.1) y.2) (c.run x).val _
    (Fits.lift hd hv.later d.bounded) (both ha ht) hj
  simp only [Cmd.run,Cmd.trace]
  exact ⟨r,hr.plus he _,unpackState hy⟩
end WM.Bits.State
