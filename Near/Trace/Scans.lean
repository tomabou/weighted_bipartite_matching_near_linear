import BitBound.Trace
import WeightedMatching.Independence.Scans

/-!
# Equality of the scalar traces of two stateful scans

This is stronger than equality of the answers and the two lengths.
The relation on the memories is only required on cells used by the scan.
-/
namespace WM.Machine
variable {σ Γ A B : Type}

theorem scanTrace_equiv (body : B → A → Run B) (emit : B → A → List ℝ)
    (R : B → B → Prop) {l : List A} {x y : B}
    (hi : R x y)
    (hs : ∀ a ∈ l, ∀ x y, R x y → emit x a = emit y a ∧ R (body x a).val (body y a).val) :
    scanTrace body emit l x = scanTrace body emit l y ∧
      R (runScan body l x).val (runScan body l y).val := by
  induction l generalizing x y with
  | nil => exact ⟨rfl,hi⟩
  | cons a l ih =>
    obtain ⟨h,h'⟩ := hs a List.mem_cons_self x y hi
    obtain ⟨b,b'⟩ := ih h' (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    exact ⟨by simp only [scanTrace,h,b],b'⟩

namespace Cmd
variable {l : Γ → List A} {z : Γ → B} {s t : σ}
  {f h : Effect σ Γ A}

theorem trace_changeFun (p : Cmd ℝ f) (eq : ∀ x s, f x s = h x s) (x : Γ) (s : σ) :
    (p.changeFun eq).trace x s = p.trace x s := by
  have he : f = h := funext (fun x => funext (eq x))
  subst h
  rfl

theorem trace_seq {g : Effect σ A B} (p : Cmd ℝ f) (q : Cmd ℝ g) (x : Γ) (s : σ) :
    (p.seq q).trace x s = p.trace x s ++ q.trace (f x s).1 (f x s).2 := by
  simp only [trace,value]

theorem trace_bind {g : Effect σ (Γ × A) B} (p : Cmd ℝ f) (q : Cmd ℝ g) (x : Γ) (s : σ) :
    (p.bind q).trace x s = p.trace x s ++ q.trace (x,(f x s).1) (f x s).2 := by
  simp only [trace,value]

theorem trace_pure {a : Γ → A} (p : Code ℝ a) (x : Γ) (s : σ) :
    (Cmd.pure p).trace x s = p.trace x := by rw [trace]

theorem trace_read (i : ℕ) (s : Buffer A) :
    (Cmd.read (W := ℝ)).trace i s = [(i:ℝ)] := by rw [trace]

theorem trace_write (i : ℕ × A) (s : Buffer A) :
    (Cmd.write (W := ℝ)).trace i s = [(i.1:ℝ)] := by rw [trace]

theorem trace_left {τ : Type} (p : Cmd ℝ f) (x : Γ) (s : σ × τ) :
    p.left.trace x s = p.trace x s.1 := by rw [trace]

theorem trace_right {τ : Type} (p : Cmd ℝ f) (x : Γ) (s : τ × σ) :
    p.right.trace x s = p.trace x s.2 := by rw [trace]

theorem trace_branch {b : Γ → Bool} (test : Code ℝ b)
    (p : Cmd ℝ f) (q : Cmd ℝ h) (x : Γ) (s : σ) :
    (branch test p q).trace x s =
      test.trace x ++ (if b x then p.trace x s else q.trace x s) := by
  simp only [trace,Code.value]

theorem trace_caseOpt {b : Γ → Option A} {n : Effect σ Γ B} {t : Effect σ (Γ × A) B}
    (test : Code ℝ b) (p : Cmd ℝ n) (q : Cmd ℝ t) (x : Γ) (s : σ) :
    (caseOpt test p q).trace x s =
      test.trace x ++ (b x).elim (p.trace x s) (fun a => q.trace (x,a) s) := by
  simp only [trace,Code.value]
  cases b x <;> rfl

theorem trace_before {g : Effect σ Γ B} (p : Cmd ℝ f) (q : Cmd ℝ g) (x : Γ) (s : σ) :
    (p.before q).trace x s = p.trace x s ++ q.trace x (f x s).2 := by
  simp only [before,trace_bind,trace_seq,trace_pure,Code.arg,Code.fst,Code.trace,
    Op.scalars,List.nil_append]

theorem trace_onInput {p : Γ → A} {q : Effect σ A B} (a : Code ℝ p) (b : Cmd ℝ q)
    (x : Γ) (s : σ) :
    (onInput a b).trace x s = a.trace x ++ b.trace (p x) s := by
  simp only [trace,value]

theorem trace_scan {d : Effect σ (Γ × B × A) B}
    (ls : Code ℝ l) (init : Code ℝ z) (body : Cmd ℝ d) (x : Γ) (R : σ → σ → Prop)
    (hi : R s t)
    (hs : ∀ a ∈ l x, ∀ b s t, R s t →
       body.trace (x,b,a) s = body.trace (x,b,a) t ∧
       (d (x,b,a) s).1 = (d (x,b,a) t).1 ∧ R (d (x,b,a) s).2 (d (x,b,a) t).2) :
    (scan ls init body).trace x s = (scan ls init body).trace x t ∧
      (effScan l z d x s).1 = (effScan l z d x t).1 ∧
      R (effScan l z d x s).2 (effScan l z d x t).2 := by
  rw [← value (scan ls init body) x s,← value (scan ls init body) x t]
  simp only [trace,run,Code.value]
  let step (v : B × σ) (a : A) : Run (B × σ) :=
    ⟨(body.run (x,v.1,a) v.2).val,(body.run (x,v.1,a) v.2).time+3⟩
  let emit (v : B × σ) (a : A) := body.trace (x,v.1,a) v.2
  have hh := scanTrace_equiv step emit (fun a b : B × σ => a.1=b.1 ∧ R a.2 b.2)
    (x:=(z x,s)) (y:=(z x,t)) (l:=l x) ⟨rfl,hi⟩
  have hu : ∀ a ∈ l x, ∀ u v : B × σ, u.1=v.1 ∧ R u.2 v.2 →
      emit u a=emit v a ∧ ((step u a).val.1=(step v a).val.1 ∧
        R (step u a).val.2 (step v a).val.2) := by
    rintro a ha ⟨b,u⟩ ⟨c,v⟩ ⟨rfl,ht⟩
    simpa only [step,emit,value] using hs a ha b u v ht
  exact ⟨congrArg (fun l => ls.trace x ++ init.trace x ++ l) (hh hu).1,(hh hu).2⟩

theorem trace_each {d : Effect σ (Γ × A) B} (ls : Code ℝ l) (body : Cmd ℝ d)
    (x : Γ) (R : σ → σ → Prop) (hi : R s t)
    (hs : ∀ a ∈ l x, ∀ s t, R s t →
      body.trace (x,a) s = body.trace (x,a) t ∧ R (d (x,a) s).2 (d (x,a) t).2) :
    (each ls body).trace x s = (each ls body).trace x t := by
  rw [each,trace_changeFun,trace_changeFun]
  refine (trace_scan _ _ _ x R hi ?_).1
  intro a ha b u v h
  have ht := hs a ha u v h
  simp only [trace_seq,ht.1,trace_pure]
  exact ⟨rfl,trivial,ht.2⟩

theorem trace_each_const {d : Effect σ (Γ × A) B} (ls : Code ℝ l) (body : Cmd ℝ d)
    (x : Γ) (s t : σ)
    (hs : ∀ a ∈ l x, ∀ s t, body.trace (x,a) s = body.trace (x,a) t) :
    (each ls body).trace x s = (each ls body).trace x t :=
  trace_each ls body x (fun _ _ => True) trivial (fun _ ha _ _ _ => ⟨hs _ ha _ _,trivial⟩)

theorem trace_scan_then {d : Effect σ (Γ × B × A) B} {g : B → B}
    (ls : Code ℝ l) (init : Code ℝ z) (body : Cmd ℝ d) (endp : Code ℝ g) (x : Γ)
    (hs : ∀ a ∈ l x, ∀ b,
       body.trace (x,b,a) s = body.trace (x,b,a) t ∧ (d (x,b,a) s).1 = (d (x,b,a) t).1 ∧
        (d (x,b,a) s).2=s ∧ (d (x,b,a) t).2=t) :
    ((scan ls init body).seq (.pure endp)).trace x s =
      ((scan ls init body).seq (.pure endp)).trace x t := by
  have hh := trace_scan ls init body x (fun u v => u=s ∧ v=t) (s:=s) (t:=t) ⟨rfl,rfl⟩
    (fun a ha b u v h => by obtain ⟨rfl,rfl⟩ := h; exact hs a ha b)
  rw [trace_seq,trace_seq,hh.1,hh.2.1]
  rfl

theorem trace_readMap {b : Reading σ (Γ × A) B}
    (ls : Code ℝ l) (body : Cmd ℝ (reading b)) (x : Γ)
    (h : ∀ a ∈ l x, b (x,a) s = b (x,a) t ∧ body.trace (x,a) s = body.trace (x,a) t) :
    (readMap ls body).trace x s = (readMap ls body).trace x t := by
  rw [readMap,trace_changeFun,trace_changeFun]
  apply trace_scan_then
  intro a ha y
  obtain ⟨he,ht⟩ := h a ha
  simp only [trace_bind,trace_onInput,trace_pure,reading,he,ht]
  exact ⟨trivial,trivial,trivial,trivial⟩

theorem trace_readFilter {b : Reading σ (Γ × A) Bool}
    (ls : Code ℝ l) (body : Cmd ℝ (reading b)) (x : Γ)
    (h : ∀ a ∈ l x, b (x,a) s = b (x,a) t ∧ body.trace (x,a) s = body.trace (x,a) t) :
    (readFilter ls body).trace x s = (readFilter ls body).trace x t := by
  rw [readFilter,trace_changeFun,trace_changeFun]
  apply trace_scan_then
  intro a ha y
  obtain ⟨he,ht⟩ := h a ha
  simp only [trace_bind,trace_onInput,trace_pure,reading,he,ht]
  exact ⟨trivial,trivial,trivial,trivial⟩

end Cmd
end WM.Machine
