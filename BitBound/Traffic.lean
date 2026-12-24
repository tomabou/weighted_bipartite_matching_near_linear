import BitBound.Trace

/-!
One scalar instruction has at most two numeric inputs and one numeric
output. Even including the addresses and counters, the number of scalars
in the trace is at most three times the cost of the very same evaluation.
-/
namespace WM.Machine
variable {A B Γ σ : Type}

private theorem scan_length (p : B → A → Run B) (emit : B → A → List ℝ)
    (xs : List A) (b : B) (h : ∀ y x, (emit y x).length ≤ 3*(p y x).time) :
    (scanTrace p emit xs b).length ≤ 3*(runScan p xs b).time := by
  induction xs generalizing b with
  | nil => simp [scanTrace,runScan]
  | cons x l ih =>
    have := h b x
    have := ih (p b x).val
    simp only [scanTrace,runScan,List.length_append]
    omega

private theorem loop_length (p : A → Run (A ⊕ B)) (emit : A → List ℝ)
    (n : ℕ) (a : A) (h : ∀ y, (emit y).length ≤ 3*(p y).time) :
    (loopTrace p emit n a).length ≤ 3*(runLoop p n a).time := by
  induction n generalizing a with
  | zero => simp [loopTrace,runLoop]
  | succ n ih =>
    have := h a
    simp only [loopTrace,runLoop,List.length_append,List.length_cons,List.length_nil]
    cases (p a).val with
    | inl y => have := ih y; dsimp only; omega
    | inr _ => simp only [List.length_nil]; omega

theorem Code.trace_length {f : Γ → A} (p : Code ℝ f) (x : Γ) :
    (p.trace x).length ≤ 3*(p.run x).time := by
  induction p with
  | atom a => cases a <;> simp [trace,run,Op.scalars,Op.steps]
  | pair p q hp hq =>
    have := hp x; have := hq x
    simp only [trace,run,List.length_append]; omega
  | seq p q hp hq =>
    have := hp x; have := hq (p.run x).val
    simp only [trace,run,List.length_append]; omega
  | inl p h | inr p h => have := h x; simp only [trace,run]; omega
  | branch t p q ht hp hq =>
    have := ht x; have := hp x; have := hq x
    simp only [trace,run,List.length_append]; split <;> omega
  | caseOpt t p q ht hp hq =>
    have := ht x; have := hp x
    simp only [trace,run,List.length_append]
    cases (t.run x).val with
    | none => dsimp only; omega
    | some a => have := hq (x,a); dsimp only; omega
  | caseSum t p q ht hp hq =>
    have := ht x
    simp only [trace,run,List.length_append]
    cases (t.run x).val with
    | inl a => have := hp (x,a); dsimp only; omega
    | inr b => have := hq (x,b); dsimp only; omega
  | scan l z p hl hz hp =>
    have := hl x; have := hz x
    have := scan_length (fun a b => p.run (x,a,b)) (fun a b => p.trace (x,a,b))
      (l.run x).val (z.run x).val (fun a b => hp (x,a,b))
    simp only [trace,run,List.length_append]; omega
  | loop n z p hn hz hp =>
    have := hn x; have := hz x
    have := loop_length (fun a => p.run (x,a)) (fun a => p.trace (x,a))
      (n.run x).val (z.run x).val (fun a => hp (x,a))
    simp only [trace,run,List.length_append]; omega

theorem Cmd.trace_length {f : Effect σ Γ A} (p : Cmd ℝ f) (x : Γ) (s : σ) :
    (p.trace x s).length ≤ 3*(p.run x s).time := by
  induction p with
  | pure p => have := p.trace_length x; simp only [trace,run]; omega
  | read | write => simp [trace,run]
  | left p h => have := h x s.1; simp only [trace,run]; omega
  | right p h => have := h x s.2; simp only [trace,run]; omega
  | seq p q hp hq =>
    have := hp x s; have := hq (p.run x s).val.1 (p.run x s).val.2
    simp only [trace,run,List.length_append]; omega
  | bind p q hp hq =>
    have := hp x s; have := hq (x,(p.run x s).val.1) (p.run x s).val.2
    simp only [trace,run,List.length_append]; omega
  | branch t p q hp hq =>
    have := t.trace_length x; have := hp x s; have := hq x s
    simp only [trace,run,List.length_append]; split <;> omega
  | caseOpt t p q hp hq =>
    have := t.trace_length x; have := hp x s
    simp only [trace,run,List.length_append]
    cases (t.run x).val with
    | none => dsimp only; omega
    | some a => have := hq (x,a) s; dsimp only; omega
  | caseSum t p q hp hq =>
    have := t.trace_length x
    simp only [trace,run,List.length_append]
    cases (t.run x).val with
    | inl a => have := hp (x,a) s; dsimp only; omega
    | inr b => have := hq (x,b) s; dsimp only; omega
  | scan l z p hp =>
    have := l.trace_length x; have := z.trace_length x
    have := scan_length (fun a b => let r := p.run (x,a.1,b) a.2; ⟨r.val,r.time+3⟩)
      (fun a b => p.trace (x,a.1,b) a.2) (l.run x).val ((z.run x).val,s)
      (fun a b => (hp _ _).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
    dsimp only at this
    simp only [trace,run,List.length_append]; omega
  | loop n z p hp =>
    have := n.trace_length x; have := z.trace_length x
    have := loop_length (fun a => let r := p.run (x,a.1) a.2; ⟨nextState r.val,r.time+8⟩)
      (fun a => p.trace (x,a.1) a.2) (n.run x).val ((z.run x).val,s)
      (fun a => (hp _ _).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
    dsimp only at this
    simp only [trace,run,List.length_append]; omega

end WM.Machine
