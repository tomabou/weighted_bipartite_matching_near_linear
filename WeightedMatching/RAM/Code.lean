import WeightedMatching.Repeat

/-!
# Stateful extension of the costed language

A buffer is a mathematical model of indexed cells. The interpreter
threads the store separately from values. Only one current version of a
buffer is available. No instruction exposes a buffer as a first-class
value, clones a store, or initializes all its cells for free. Theorems
about an algorithm quantify over the entry contents of its scratch space.
-/
namespace WM.Machine

abbrev Buffer (A : Type) := ℕ → A
abbrev Effect (σ Γ A : Type) := Γ → σ → A × σ

variable {σ τ Γ A B C : Type}

def put (v : Buffer A) (i : ℕ) (x : A) : Buffer A := fun j => if j = i then x else v j

@[simp] theorem get_put (v : Buffer A) (i : ℕ) (x : A) : put v i x i = x := by simp [put]
theorem get_ne {i j : ℕ} (h : j ≠ i) (v : Buffer A) (x : A) : put v i x j = v j :=
  if_neg h

def effSeq (f : Effect σ Γ A) (g : Effect σ A B) : Effect σ Γ B :=
  fun x s => let r := f x s; g r.1 r.2

def effBind (f : Effect σ Γ A) (g : Effect σ (Γ × A) B) : Effect σ Γ B :=
  fun x s => let r := f x s; g (x,r.1) r.2

def effScan (l : Γ → List A) (z : Γ → B) (f : Effect σ (Γ × B × A) B) : Effect σ Γ B :=
  fun x s => (l x).foldl (fun a b => f (x,a.1,b) a.2) (z x,s)

def nextState (r : (A ⊕ B) × σ) : (A × σ) ⊕ (B × σ) :=
  r.1.elim (fun a => .inl (a,r.2)) (fun b => .inr (b,r.2))

def resultState (r : (A × σ) ⊕ (B × σ)) : (A ⊕ B) × σ :=
  r.elim (fun a => (.inl a.1,a.2)) (fun b => (.inr b.1,b.2))

def effLoop (n : Γ → ℕ) (z : Γ → A) (f : Effect σ (Γ × A) (A ⊕ B)) :
    Effect σ Γ (A ⊕ B) :=
  fun x s => resultState (iterate (fun a => nextState (f (x,a.1) a.2)) (n x) (z x,s))

/-- The two focus instructions only pass references to statically named
components of the store. Branches and scans take pure expressions for
their tests and initial values. Reading cells can be sequenced before them. -/
inductive Cmd (W : Type) [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W] :
    {σ Γ A : Type} → Effect σ Γ A → Type 1 where
  | pure {σ Γ A : Type} {f : Γ → A} (p : Code W f) :
      Cmd W (fun x (s : σ) => (f x,s))
  | read {A : Type} : Cmd W (fun i (v : Buffer A) => (v i,v))
  | write {A : Type} :
      Cmd W (fun (a : ℕ × A) (v : Buffer A) => ((),put v a.1 a.2))
  | left {σ τ Γ A : Type} {f : Effect σ Γ A} (p : Cmd W f) :
      Cmd W (fun x (s : σ × τ) => let r := f x s.1; (r.1,r.2,s.2))
  | right {σ τ Γ A : Type} {f : Effect τ Γ A} (p : Cmd W f) :
      Cmd W (fun x (s : σ × τ) => let r := f x s.2; (r.1,s.1,r.2))
  | seq {σ Γ A B : Type} {f : Effect σ Γ A} {g : Effect σ A B} (p : Cmd W f) (q : Cmd W g) :
      Cmd W (effSeq f g)
  | bind {σ Γ A B : Type} {f : Effect σ Γ A} {g : Effect σ (Γ × A) B}
      (p : Cmd W f) (q : Cmd W g) : Cmd W (effBind f g)
  | branch {σ Γ A : Type} {b : Γ → Bool} {f g : Effect σ Γ A}
      (test : Code W b) (yes : Cmd W f) (no : Cmd W g) :
      Cmd W (fun x s => if b x then f x s else g x s)
  | caseOpt {σ Γ A B : Type} {b : Γ → Option A} {f : Effect σ Γ B} {g : Effect σ (Γ × A) B}
      (test : Code W b) (n : Cmd W f) (t : Cmd W g) :
      Cmd W (fun x s => (b x).elim (f x s) (fun a => g (x,a) s))
  | caseSum {σ Γ A B C : Type} {b : Γ → A ⊕ B}
      {f : Effect σ (Γ × A) C} {g : Effect σ (Γ × B) C}
      (test : Code W b) (l : Cmd W f) (r : Cmd W g) :
      Cmd W (fun x s => (b x).elim (fun a => f (x,a) s) (fun b => g (x,b) s))
  | scan {σ Γ A B : Type} {l : Γ → List A} {z : Γ → B} {f : Effect σ (Γ × B × A) B}
      (ls : Code W l) (init : Code W z) (body : Cmd W f) : Cmd W (effScan l z f)
  | loop {σ Γ A B : Type} {n : Γ → ℕ} {z : Γ → A} {f : Effect σ (Γ × A) (A ⊕ B)}
      (fuel : Code W n) (init : Code W z) (body : Cmd W f) : Cmd W (effLoop n z f)

namespace Cmd
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def run {σ Γ A : Type} {f : Effect σ Γ A} : Cmd W f → Γ → σ → Run (A × σ)
  | .pure p, x, s => let r := p.run x; ⟨(r.val,s), r.time+1⟩
  | .read, i, v => ⟨(v i,v),2⟩
  | .write, x, v => ⟨((),put v x.1 x.2),5⟩
  | .left p, x, s =>
    let r := p.run x s.1
    ⟨(r.val.1,r.val.2,s.2),r.time+5⟩
  | .right p, x, s =>
    let r := p.run x s.2
    ⟨(r.val.1,s.1,r.val.2),r.time+5⟩
  | .seq p q, x, s =>
    let r := p.run x s
    let t := q.run r.val.1 r.val.2
    ⟨t.val,r.time+t.time+3⟩
  | .bind p q, x, s =>
    let r := p.run x s
    let t := q.run (x,r.val.1) r.val.2
    ⟨t.val,r.time+t.time+4⟩
  | .branch test p q, x, s =>
    let r := test.run x
    let t := if r.val then p.run x s else q.run x s
    ⟨t.val,r.time+t.time+1⟩
  | .caseOpt test p q, x, s =>
    let r := test.run x
    let t := match r.val with
      | none => p.run x s
      | some a => q.run (x,a) s
    ⟨t.val,r.time+t.time+3⟩
  | .caseSum test p q, x, s =>
    let r := test.run x
    let t := match r.val with
      | .inl a => p.run (x,a) s
      | .inr b => q.run (x,b) s
    ⟨t.val,r.time+t.time+3⟩
  | .scan ls z p, x, s =>
    let r := ls.run x
    let t := z.run x
    let out := runScan (fun a b =>
      let u := p.run (x,a.1,b) a.2
      ⟨u.val,u.time+3⟩) r.val (t.val,s)
    ⟨out.val,r.time+t.time+out.time+2⟩
  | .loop n z p, x, s =>
    let r := n.run x
    let t := z.run x
    let out := runLoop (fun a =>
      let u := p.run (x,a.1) a.2
      ⟨nextState u.val,u.time+8⟩) r.val (t.val,s)
    ⟨resultState out.val,r.time+t.time+out.time+7⟩

variable {f : Effect σ Γ A}

def time (p : Cmd W f) (x : Γ) (s : σ) := (p.run x s).time

@[simp] theorem value (p : Cmd W f) (x : Γ) (s : σ) : (p.run x s).val = f x s := by
  induction p with
  | pure p => simp only [run,Code.value]
  | read => rfl
  | write => rfl
  | left p ih => simp only [run,ih]
  | right p ih => simp only [run,ih]
  | seq p q ih jh => simp only [run,ih,jh,effSeq]
  | bind p q ih jh => simp only [run,ih,jh,effBind]
  | branch test p q ih jh =>
    simp only [run,Code.value]; split <;> simp only [ih,jh]
  | caseOpt test p q ih jh =>
    simp only [run,Code.value]; split <;> simp_all only [Option.elim]
  | caseSum test p q ih jh =>
    simp only [run,Code.value]; split <;> simp_all only [Sum.elim]
  | scan ls z p ih =>
    simp only [run,effScan,Code.value]
    apply runScan_val
    exact fun _ _ => ih _ _
  | loop n z p ih =>
    simp only [run,effLoop,Code.value]
    exact congrArg resultState (runLoop_val _ _ (fun _ => congrArg nextState (ih _ _)) _ _)

end Cmd
end WM.Machine
