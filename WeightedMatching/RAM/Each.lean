import WeightedMatching.RAM.Amortized

/-! A scan for effects, without an accumulated result. -/
namespace WM.Machine.Cmd
open Code
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {σ Γ A B : Type} {l : Γ → List A} {d : Effect σ (Γ × A) B}

abbrev onInput {f : Γ → A} {g : Effect σ A B} (p : Code W f) (q : Cmd W g) :
    Cmd W (fun x s => g (f x) s) := (Cmd.pure p).seq q

theorem time_onInput {f : Γ → A} {g : Effect σ A B} (p : Code W f) (q : Cmd W g)
    (x : Γ) (s : σ) : (onInput p q).time x s = p.time x + q.time (f x) s + 4 := by
  rw [onInput,Cmd.time_seq,time_pure]
  dsimp only
  omega

def effEach (l : Γ → List A) (d : Effect σ (Γ × A) B) : Effect σ Γ Bool :=
  fun x s => (false, (l x).foldl (fun t a => (d (x,a) t).2) s)

def each (ls : Code W l) (body : Cmd W d) : Cmd W (effEach l d) :=
  (Cmd.scan ls (Code.atom (.flag false))
    (f := fun x : Γ × Bool × A => fun s => (false,(d (x.1,x.2.2) s).2))
    ((onInput (arg.fst.pair arg.snd.snd) body).seq (Cmd.pure (.atom (.flag false))))).changeFun
    (by
      intro x s
      unfold effScan effEach
      induction l x generalizing s with
      | nil => rfl
      | cons a t ih => exact ih _)

theorem each_le (ls : Code W l) (body : Cmd W d) (x : Γ) (s : σ) (k : ℕ)
    (h : ∀ a ∈ l x, ∀ t, body.time (x,a) t ≤ k) :
    (each ls body).time x s ≤ ls.time x + (27+k)*(l x).length+4 := by
  rw [each,time_changeFun]
  apply le_trans (Cmd.scan_le _ _ _ _ _ (18+k) ?_)
  · simp only [Code.time_atom,WM.Machine.Op.steps,Nat.add_mul]
    omega
  · intro a ha _ t
    have := h a ha t
    rw [Cmd.time_seq,time_onInput,time_pure]
    scalar_time
    omega

end WM.Machine.Cmd
