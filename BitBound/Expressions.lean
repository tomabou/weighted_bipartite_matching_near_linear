import BitBound.Travel

/-! Compositional rules for pure pseudocode. An accumulator keeps
one fixed grade throughout a scan or bounded loop. -/
namespace WM.Bits.Pure
open Machine
open Grade (bot)

theorem cast {Γ A : Type} {f g : Γ → A} (p : Code ℝ f) (h : ∀ x, f x=g x)
    [Data Γ] [Data A] (i o : Grade)
    (hp : Safe p i o) : Safe (p.castFun h) i o := by
  have he := funext h
  subst g
  exact hp

theorem pair {Γ A B : Type} {f : Γ → A} {g : Γ → B}
    (p : Code ℝ f) (q : Code ℝ g) [Data Γ] [Data A] [Data B] (i a b : Grade)
    (hp : Safe p i a) (hq : Safe q i b) : Safe (p.pair q) i (a.pair b) := by
  intro w x hx
  obtain ⟨u,hu,ha⟩ := hp w x hx
  obtain ⟨v,hv,hb⟩ := hq u x (keep hu.later hx)
  simp only [Code.run,Code.trace]
  exact ⟨v,hu.plus hv _,both (keep hv.later ha) hb⟩

theorem seq {Γ A B : Type} {f : Γ → A} {g : A → B}
    (p : Code ℝ f) (q : Code ℝ g) [Data Γ] [Data A] [Data B] (i a b : Grade)
    (hp : Safe p i a) (hq : Safe q a b) : Safe (p.seq q) i b := by
  intro w x hx
  obtain ⟨u,hu,ha⟩ := hp w x hx
  obtain ⟨v,hv,hb⟩ := hq u _ ha
  simp only [Code.run,Code.trace]
  exact ⟨v,hu.plus hv _,hb⟩

theorem branch {Γ A : Type} {t : Γ → Bool} {f g : Γ → A}
    (c : Code ℝ t) (p : Code ℝ f) (q : Code ℝ g)
    [Data Γ] [Data A] (i a b : Grade)
    (hc : Safe c i a) (hp : Safe p i b) (hq : Safe q i b) : Safe (c.branch p q) i b := by
  intro w x hx
  obtain ⟨u,hu,_⟩ := hc w x hx
  simp only [Code.run,Code.trace]
  split
  · obtain ⟨v,hv,hb⟩ := hp u x (keep hu.later hx)
    exact ⟨v,hu.plus hv _,hb⟩
  · obtain ⟨v,hv,hb⟩ := hq u x (keep hu.later hx)
    exact ⟨v,hu.plus hv _,hb⟩

theorem caseOpt {Γ A B : Type} {t : Γ → Option A} {f : Γ → B} {g : Γ × A → B}
    (c : Code ℝ t) (p : Code ℝ f) (q : Code ℝ g)
    [Data Γ] [Data A] [Data B] (i a b : Grade)
    (hc : Safe c i a) (hp : Safe p i b) (hq : Safe q (i.pair a) b) :
    Safe (c.caseOpt p q) i b := by
  intro w x hx
  obtain ⟨u,hu,ha⟩ := hc w x hx
  simp only [Code.run,Code.trace]
  cases he : (c.run x).val with
  | none =>
    obtain ⟨v,hv,hb⟩ := hp u x (keep hu.later hx)
    exact ⟨v,hu.plus hv _,hb⟩
  | some y =>
    rw [he] at ha
    obtain ⟨v,hv,hb⟩ := hq u (x,y) (both (keep hu.later hx) (show ok u a y from ha))
    exact ⟨v,hu.plus hv _,hb⟩

theorem inl {Γ A B : Type} {f : Γ → A} (p : Code ℝ f)
    [Data Γ] [Data A] [Data B] (i a : Grade)
    (hp : Safe p i a) : Safe (p.inl (B:=B)) i (a.pair bot) := by
  intro w x hx
  obtain ⟨u,hu,ha⟩ := hp w x hx
  simp only [Code.run,Code.trace]
  refine ⟨u,hu.more (Nat.le_succ _),?_⟩
  change ok u (a.pair bot).left _
  rwa [Grade.left_pair]

theorem inr {Γ A B : Type} {f : Γ → B} (p : Code ℝ f)
    [Data Γ] [Data A] [Data B] (i b : Grade)
    (hp : Safe p i b) : Safe (p.inr (A:=A)) i (bot.pair b) := by
  intro w x hx
  obtain ⟨u,hu,hb⟩ := hp w x hx
  simp only [Code.run,Code.trace]
  refine ⟨u,hu.more (Nat.le_succ _),?_⟩
  change ok u (bot.pair b).right _
  rwa [Grade.right_pair]

theorem caseSum {Γ A B C : Type} {t : Γ → A ⊕ B} {f : Γ × A → C} {g : Γ × B → C}
    (c : Code ℝ t) (p : Code ℝ f) (q : Code ℝ g)
    [Data Γ] [Data A] [Data B] [Data C] (i a b : Grade)
    (hc : Safe c i a) (hp : Safe p (i.pair a.left) b) (hq : Safe q (i.pair a.right) b) :
    Safe (c.caseSum p q) i b := by
  intro w x hx
  obtain ⟨u,hu,ha⟩ := hc w x hx
  simp only [Code.run,Code.trace]
  cases he : (c.run x).val with
  | inl y =>
    rw [he] at ha
    obtain ⟨v,hv,hb⟩ := hp u (x,y) (both (keep hu.later hx) (show ok u a.left y from ha))
    exact ⟨v,hu.plus hv _,hb⟩
  | inr y =>
    rw [he] at ha
    obtain ⟨v,hv,hb⟩ := hq u (x,y) (both (keep hu.later hx) (show ok u a.right y from ha))
    exact ⟨v,hu.plus hv _,hb⟩

theorem scan {Γ A B : Type} {l : Γ → List A} {z : Γ → B} {f : Γ × B × A → B}
    (ls : Code ℝ l) (init : Code ℝ z) (p : Code ℝ f)
    [Data Γ] [Data A] [Data B] (i a b : Grade)
    (hl : Safe ls i a) (hz : Safe init i b) (hp : Safe p (i.pair (b.pair a)) b) :
    Safe (ls.scan init p) i b := by
  intro w x hx
  obtain ⟨u,hu,ha⟩ := hl w x hx
  obtain ⟨v,hv,hb⟩ := hz u x (keep hu.later hx)
  have hr := hu.join hv
  obtain ⟨r,ht,hy⟩ := Bits.scan
    (fun y z => p.run (x,y,z)) (fun y z => p.trace (x,y,z)) _ _
    (keep hv.later ha) hb
    (fun _ ht _ _ hy hz => hp _ _ (both (keep (hr.later.trans ht) hx) (both hy hz)))
  simp only [Code.run,Code.trace]
  exact ⟨r,hr.plus ht _,hy⟩

theorem loop {Γ A B : Type} {n : Γ → ℕ} {z : Γ → A} {f : Γ × A → A ⊕ B}
    (c : Code ℝ n) (init : Code ℝ z) (p : Code ℝ f)
    [Data Γ] [Data A] [Data B] (i a b d : Grade)
    (hn : Safe c i d) (hz : Safe init i a) (hp : Safe p (i.pair a) (a.pair b)) :
    Safe (c.loop init p) i (a.pair b) := by
  intro w x hx
  obtain ⟨u,hu,hd⟩ := hn w x hx
  obtain ⟨v,hv,ha⟩ := hz u x (keep hu.later hx)
  have hr := hu.join hv
  obtain ⟨r,ht,hy⟩ := Bits.loop
    (fun y => p.run (x,y)) (fun y => p.trace (x,y)) (c.run x).val _
    (Fits.lift hd hv.later d.bounded) ha
    (fun _ ht _ hy => hp _ _ (both (keep (hr.later.trans ht) hx) hy))
  simp only [Code.run,Code.trace]
  exact ⟨r,hr.plus ht _,hy⟩

end WM.Bits.Pure
