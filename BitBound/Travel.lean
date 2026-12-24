import BitBound.Grades
namespace WM.Bits
open Machine

variable {w v u : Window} {m n t : ℕ} {l r : List ℝ} {a b c d : Grade}
  {A B Γ σ : Type}

/-- The auxiliary clock advances at most as many times as the actual
instruction count. All previously seen scalars still fit after a step. -/
structure Travel (w v : Window) (time : ℕ) (log : List ℝ) : Prop where
  later : Later w v
  bound : v.t ≤ w.t + time
  seen : ∀ x ∈ log, Fits v cap x

namespace Travel
theorem empty (w : Window) (t : ℕ) : Travel w w t [] :=
  ⟨.refl _,Nat.le_add_right _ _,by simp⟩
theorem more (h : Travel w v m l) (ht : m≤t) : Travel w v t l := by
  exact ⟨h.later,h.bound.trans (Nat.add_le_add_left ht _),h.seen⟩
theorem join (p : Travel w v m l) (q : Travel v u n r) : Travel w u (m+n) (l++r) := by
  refine ⟨p.later.trans q.later,?_,?_⟩
  · have := p.bound
    have := q.bound
    omega
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact (p.seen x h).keep q.later
    · exact q.seen x h

theorem plus (p : Travel w v m l) (q : Travel v u n r) (k : ℕ) :
    Travel w u (m+n+k) (l++r) := (p.join q).more (Nat.le_add_right _ _)

theorem counters (h : Fits w cap ((n+1:ℕ):ℝ)) : Travel w w 0 [((n+1:ℕ):ℝ),n] := by
  refine ⟨.refl _,le_refl _,?_⟩
  simpa only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    using (show Fits w cap ((n+1:ℕ):ℝ) ∧ Fits w cap n from ⟨h,h.smaller (Nat.le_succ _)⟩)
end Travel

variable [Data Γ] [Data A] [Data B] [Data σ]

def Safe {f : Γ → A} (p : Code ℝ f) (i o : Grade) : Prop :=
  ∀ w x, ok w i x → ∃ v, Travel w v (p.run x).time (p.trace x) ∧ ok v o (p.run x).val

def SafeM {f : Effect σ Γ A} (p : Cmd ℝ f) (i o : Grade) : Prop :=
  ∀ w x s, ok w i (x,s) → ∃ v, Travel w v (p.run x s).time (p.trace x s) ∧ ok v o (p.run x s).val

theorem Safe.relax {f : Γ → A} {p : Code ℝ f} (h : Safe p a b)
    (hi : Grade.sub c a=true) (ho : Grade.sub b d=true) : Safe p c d := by
  intro w x hx
  obtain ⟨v,hs,hv⟩ := h w x (widen hi hx)
  exact ⟨v,hs,widen ho hv⟩

theorem SafeM.relax {f : Effect σ Γ A} {p : Cmd ℝ f} (h : SafeM p a b)
    (hi : Grade.sub c a=true) (ho : Grade.sub b d=true) : SafeM p c d := by
  intro w x s hx
  obtain ⟨v,hs,hv⟩ := h w x s (widen hi hx)
  exact ⟨v,hs,widen ho hv⟩

theorem scan (p : B → A → Run B) (emit : B → A → List ℝ) (xs : List A) (z : B)
    (hx : ok w a xs) (hz : ok w b z)
    (h : ∀ v, Later w v → ∀ y x, ok v b y → ok v a x →
      ∃ u, Travel v u (p y x).time (emit y x) ∧ ok u b (p y x).val) :
    ∃ v, Travel w v (runScan p xs z).time (scanTrace p emit xs z) ∧
      ok v b (runScan p xs z).val := by
  induction xs generalizing w z with
  | nil => exact ⟨w,.empty _ _,hz⟩
  | cons x l ih =>
    obtain ⟨u,ha,he⟩ := h w (.refl _) z x hz (hx x List.mem_cons_self)
    have hl : ok w a l := fun e h => hx e (List.mem_cons_of_mem _ h)
    obtain ⟨v,hv,hb⟩ := ih _ (keep ha.later hl) he
      (fun f hf => h f (ha.later.trans hf))
    simp only [runScan,scanTrace]
    exact ⟨v,(ha.join hv).more (by omega),hb⟩

theorem loop (p : A → Run (A ⊕ B)) (emit : A → List ℝ) (n : ℕ) (z : A)
    (hn : Fits w cap n) (hz : ok w a z)
    (h : ∀ v, Later w v → ∀ y, ok v a y →
      ∃ u, Travel v u (p y).time (emit y) ∧ ok u (Grade.pair a b) (p y).val) :
    ∃ v, Travel w v (runLoop p n z).time (loopTrace p emit n z) ∧
      ok v (Grade.pair a b) (runLoop p n z).val := by
  induction n generalizing w z with
  | zero =>
    refine ⟨w,⟨.refl _,Nat.le_add_right _ _,by simpa [loopTrace] using Fits.zero w cap⟩,?_⟩
    change ok w (Grade.pair a b).left z
    rwa [Grade.left_pair]
  | succ n ih =>
    obtain ⟨u,ha,he⟩ := h w (.refl _) z hz
    have hs := Travel.counters hn
    simp only [runLoop,loopTrace]
    cases ho : (p z).val with
    | inl y =>
      rw [ho] at he
      change ok u (Grade.pair a b).left y at he
      rw [Grade.left_pair] at he
      obtain ⟨v,hv,hb⟩ := ih y ((hn.smaller (Nat.le_succ _)).keep ha.later) he
        (fun f hf => h f (ha.later.trans hf))
      exact ⟨v,(hs.join (ha.join hv)).more (by dsimp only; omega),hb⟩
    | inr y =>
      rw [ho] at he
      exact ⟨u,(hs.join (ha.join (.empty _ 0))).more (by dsimp only; omega),he⟩

end WM.Bits
