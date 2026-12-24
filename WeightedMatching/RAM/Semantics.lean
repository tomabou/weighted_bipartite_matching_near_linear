import WeightedMatching.RAM.Code

namespace WM.Machine.Cmd
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {σ τ Γ A B C : Type} {f h : Effect σ Γ A}

def changeFun (p : Cmd W f) (eq : ∀ x s, f x s = h x s) : Cmd W h :=
  (funext (fun x => funext (eq x)) : f = h) ▸ p

@[simp] theorem time_changeFun (p : Cmd W f) (eq : ∀ x s, f x s = h x s) (x : Γ) (s : σ) :
    (p.changeFun eq).time x s = p.time x s := by
  have he : f = h := funext (fun x => funext (eq x))
  subst h
  rfl

@[simp] theorem time_pure {a : Γ → A} (p : Code W a) (x : Γ) (s : σ) :
    (Cmd.pure p).time x s = p.time x + 1 := rfl

@[simp] theorem time_read (i : ℕ) (s : Buffer A) :
    (Cmd.read (W := W)).time i s = 2 := rfl

@[simp] theorem time_write (i : ℕ × A) (s : Buffer A) :
    (Cmd.write (W := W)).time i s = 5 := rfl

@[simp] theorem time_left (p : Cmd W f) (x : Γ) (s : σ × τ) :
    p.left.time x s = p.time x s.1 + 5 := by simp only [time,run]

@[simp] theorem time_right (p : Cmd W f) (x : Γ) (s : τ × σ) :
    p.right.time x s = p.time x s.2 + 5 := by simp only [time,run]

@[simp] theorem time_seq {g : Effect σ A B} (p : Cmd W f) (q : Cmd W g) (x : Γ) (s : σ) :
    (p.seq q).time x s = p.time x s + q.time (f x s).1 (f x s).2 + 3 := by
  simp only [time,run,value]

@[simp] theorem time_bind {g : Effect σ (Γ × A) B} (p : Cmd W f) (q : Cmd W g) (x : Γ) (s : σ) :
    (p.bind q).time x s = p.time x s + q.time (x,(f x s).1) (f x s).2 + 4 := by
  simp only [time,run,value]

theorem time_branch {b : Γ → Bool} (test : Code W b) (p : Cmd W f) (q : Cmd W h) (x : Γ) (s : σ) :
    (branch test p q).time x s = test.time x + (if b x then p.time x s else q.time x s) + 1 := by
  simp only [time,run,Code.value]
  split <;> rfl

theorem time_caseOpt {b : Γ → Option A} {n : Effect σ Γ B} {t : Effect σ (Γ × A) B}
    (test : Code W b) (p : Cmd W n) (q : Cmd W t) (x : Γ) (s : σ) :
    (caseOpt test p q).time x s =
      test.time x + (b x).elim (p.time x s) (fun a => q.time (x,a) s) + 3 := by
  simp only [time,run,Code.value]
  cases b x <;> rfl

theorem time_caseSum {b : Γ → A ⊕ B} {l : Effect σ (Γ × A) C} {r : Effect σ (Γ × B) C}
    (test : Code W b) (p : Cmd W l) (q : Cmd W r) (x : Γ) (s : σ) :
    (caseSum test p q).time x s =
      test.time x + (b x).elim (fun a => p.time (x,a) s) (fun a => q.time (x,a) s) + 3 := by
  simp only [time,run,Code.value]
  cases b x <;> rfl

theorem scan_le {l : Γ → List A} {z : Γ → B} {d : Effect σ (Γ × B × A) B}
    (ls : Code W l) (init : Code W z) (body : Cmd W d) (x : Γ) (s : σ) (k : ℕ)
    (h : ∀ a ∈ l x, ∀ t v, body.time (x,t,a) v ≤ k) :
    (scan ls init body).time x s ≤ ls.time x + init.time x + (9+k)*(l x).length+3 := by
  simp only [time,run,Code.value,Code.time]
  have hh := runScan_le (fun (a : B × σ) b =>
      let u := body.run (x,a.1,b) a.2
      (⟨u.val,u.time+3⟩ : Run (B × σ))) (l x) (z x,s) (k+3)
    (fun a ha t => Nat.add_le_add_right (h a ha t.1 t.2) 3)
  rw [show 6+(k+3) = 9+k by omega] at hh
  dsimp only at hh
  omega

/-- Sequence a store operation before another command on the original input. -/
def before {g : Effect σ Γ B} (p : Cmd W f) (q : Cmd W g) :
    Cmd W (fun x s => g x (f x s).2) :=
  p.bind ((pure Code.arg.fst).seq q)

@[simp] theorem time_before {g : Effect σ Γ B} (p : Cmd W f) (q : Cmd W g) (x : Γ) (s : σ) :
    (p.before q).time x s = p.time x s + q.time x (f x s).2 + 11 := by
  simp only [before,time_bind,time_seq,time_pure,Code.arg,Code.fst,Code.time_seq,Code.time_atom,WM.Machine.Op.steps]
  omega

macro "ram_time" : tactic =>
  `(tactic| simp only [time_changeFun, time_pure, time_read, time_write, time_left, time_right,
    time_seq, time_bind, time_before, time_branch, time_caseOpt, time_caseSum, effSeq, effBind,
    Code.arg, Code.fst, Code.snd, Code.unary, Code.binary, Code.extend, Code.time_seq,
    Code.time_pair, Code.time_atom,WM.Machine.Op.steps, Code.time_branch, Code.time_inl, Code.time_inr, Code.time_caseOpt,
    Code.time_caseSum, Code.time_castFun, Code.nat_time])

end WM.Machine.Cmd
