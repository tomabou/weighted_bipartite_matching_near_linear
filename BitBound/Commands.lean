import BitBound.Travel
import WeightedMatching.RAM.Semantics

/-! Composition with a linear store. The grade of a buffer bounds
every cell. Only the addressed cell can change during a write. -/
namespace WM.Bits.State
open Machine Grade

theorem cast {σ Γ A : Type} {f g : Effect σ Γ A} (p : Cmd ℝ f) (h : ∀ x s, f x s=g x s)
    [Data σ] [Data Γ] [Data A] (i o : Grade)
    (hp : SafeM p i o) : SafeM (p.changeFun h) i o := by
  have he : f=g := funext (fun x => funext (h x))
  subst g
  exact hp

theorem pure {σ Γ A : Type} {f : Γ → A} (p : Code ℝ f)
    [Data σ] [Data Γ] [Data A] (i a : Grade)
    (hp : Safe p i.left a) : SafeM (.pure (σ:=σ) p) i (a.pair i.right) := by
  intro w x s hx
  obtain ⟨u,hu,ha⟩ := hp w x hx.1
  simp only [Cmd.run,Cmd.trace]
  exact ⟨u,hu.more (Nat.le_succ _),both ha (keep hu.later hx.2)⟩

private theorem access {w : Window} {n : ℕ} {i : Grade} (h : ok w i n) (t : ℕ) :
    Travel w w t [n] :=
  ⟨.refl _,Nat.le_add_right _ _,by simpa using (Fits.up h i.bounded : Fits w cap n)⟩

theorem read {A : Type} [Data A] (i : Grade) :
    SafeM (.read (A:=A)) i (i.right.pair i.right) := by
  intro w x s hx
  simp only [Cmd.run,Cmd.trace]
  exact ⟨w,access hx.1 _,both (hx.2 x) hx.2⟩

theorem write {A : Type} [Data A] (i o : Grade) (ha : i.right.sub o=true)
    (hb : i.left.right.sub o=true) : SafeM (.write (A:=A)) i (bot.pair o) := by
  intro w x s hx
  simp only [Cmd.run,Cmd.trace]
  have h : ok w o (put s x.1 x.2) := by
    intro n
    by_cases e : n=x.1
    · rw [e,get_put]; exact widen hb hx.1.2
    · rw [get_ne e]; exact widen ha (hx.2 n)
  exact ⟨w,access hx.1.1 _,both (show ok w bot () from trivial) h⟩

theorem left {σ τ Γ A : Type} {f : Effect σ Γ A} (p : Cmd ℝ f)
    [Data σ] [Data τ] [Data Γ] [Data A] (i a : Grade)
    (hp : SafeM p (i.left.pair i.right.left) a) :
    SafeM (p.left (τ:=τ)) i (a.left.pair (a.right.pair i.right.right)) := by
  intro w x s hx
  obtain ⟨u,hu,ha⟩ := hp w x s.1 (both hx.1 hx.2.1)
  simp only [Cmd.run,Cmd.trace]
  exact ⟨u,hu.more (Nat.le_add_right ..),both ha.1 (both ha.2 (keep hu.later hx.2.2))⟩

theorem right {σ τ Γ A : Type} {f : Effect τ Γ A} (p : Cmd ℝ f)
    [Data σ] [Data τ] [Data Γ] [Data A] (i a : Grade)
    (hp : SafeM p (i.left.pair i.right.right) a) :
    SafeM (p.right (σ:=σ)) i (a.left.pair (i.right.left.pair a.right)) := by
  intro w x s hx
  obtain ⟨u,hu,ha⟩ := hp w x s.2 (both hx.1 hx.2.2)
  simp only [Cmd.run,Cmd.trace]
  exact ⟨u,hu.more (Nat.le_add_right ..),both ha.1 (both (keep hu.later hx.2.1) ha.2)⟩

theorem seq {σ Γ A B : Type} {f : Effect σ Γ A} {g : Effect σ A B}
    (p : Cmd ℝ f) (q : Cmd ℝ g)
    [Data σ] [Data Γ] [Data A] [Data B] (i a b : Grade)
    (hp : SafeM p i a) (hq : SafeM q a b) : SafeM (p.seq q) i b := by
  intro w x s hx
  obtain ⟨u,hu,ha⟩ := hp w x s hx
  obtain ⟨v,hv,hb⟩ := hq u (p.run x s).val.1 (p.run x s).val.2 ha
  simp only [Cmd.run,Cmd.trace]
  exact ⟨v,hu.plus hv _,hb⟩

theorem bind {σ Γ A B : Type} {f : Effect σ Γ A} {g : Effect σ (Γ × A) B}
    (p : Cmd ℝ f) (q : Cmd ℝ g)
    [Data σ] [Data Γ] [Data A] [Data B] (i a b : Grade)
    (hp : SafeM p i a) (hq : SafeM q ((i.left.pair a.left).pair a.right) b) :
    SafeM (p.bind q) i b := by
  intro w x s hx
  obtain ⟨u,hu,ha⟩ := hp w x s hx
  obtain ⟨v,hv,hb⟩ := hq u _ _ (both (both (keep hu.later hx.1) ha.1) ha.2)
  simp only [Cmd.run,Cmd.trace]
  exact ⟨v,hu.plus hv _,hb⟩

theorem branch {σ Γ A : Type} {t : Γ → Bool} {f g : Effect σ Γ A}
    (c : Code ℝ t) (p : Cmd ℝ f) (q : Cmd ℝ g)
    [Data σ] [Data Γ] [Data A] (i a b : Grade)
    (hc : Safe c i.left a) (hp : SafeM p i b) (hq : SafeM q i b) :
    SafeM (.branch c p q) i b := by
  intro w x s hx
  obtain ⟨u,hu,_⟩ := hc w x hx.1
  simp only [Cmd.run,Cmd.trace]
  split
  · obtain ⟨v,hv,hb⟩ := hp u x s (keep hu.later hx)
    exact ⟨v,hu.plus hv _,hb⟩
  · obtain ⟨v,hv,hb⟩ := hq u x s (keep hu.later hx)
    exact ⟨v,hu.plus hv _,hb⟩

theorem caseOpt {σ Γ A B : Type} {t : Γ → Option A} {f : Effect σ Γ B}
    {g : Effect σ (Γ × A) B} (c : Code ℝ t) (p : Cmd ℝ f) (q : Cmd ℝ g)
    [Data σ] [Data Γ] [Data A] [Data B] (i a b : Grade)
    (hc : Safe c i.left a) (hp : SafeM p i b)
    (hq : SafeM q ((i.left.pair a).pair i.right) b) : SafeM (.caseOpt c p q) i b := by
  intro w x s hx
  obtain ⟨u,hu,ha⟩ := hc w x hx.1
  have ht := keep hu.later hx
  simp only [Cmd.run,Cmd.trace]
  cases he : (c.run x).val with
  | none =>
    obtain ⟨v,hv,hb⟩ := hp u x s ht
    exact ⟨v,hu.plus hv _,hb⟩
  | some y =>
    rw [he] at ha
    obtain ⟨v,hv,hb⟩ := hq u (x,y) s (both (both ht.1 (show ok u a y from ha)) ht.2)
    exact ⟨v,hu.plus hv _,hb⟩

theorem caseSum {σ Γ A B C : Type} {t : Γ → A ⊕ B} {f : Effect σ (Γ × A) C}
    {g : Effect σ (Γ × B) C} (c : Code ℝ t) (p : Cmd ℝ f) (q : Cmd ℝ g)
    [Data σ] [Data Γ] [Data A] [Data B] [Data C] (i a b : Grade)
    (hc : Safe c i.left a)
    (hp : SafeM p ((i.left.pair a.left).pair i.right) b)
    (hq : SafeM q ((i.left.pair a.right).pair i.right) b) : SafeM (.caseSum c p q) i b := by
  intro w x s hx
  obtain ⟨u,hu,ha⟩ := hc w x hx.1
  have ht := keep hu.later hx
  simp only [Cmd.run,Cmd.trace]
  cases he : (c.run x).val with
  | inl y =>
    rw [he] at ha
    obtain ⟨v,hv,hb⟩ := hp u (x,y) s (both (both ht.1 (show ok u a.left y from ha)) ht.2)
    exact ⟨v,hu.plus hv _,hb⟩
  | inr y =>
    rw [he] at ha
    obtain ⟨v,hv,hb⟩ := hq u (x,y) s (both (both ht.1 (show ok u a.right y from ha)) ht.2)
    exact ⟨v,hu.plus hv _,hb⟩

end WM.Bits.State
