import WeightedMatching.Semantics

/-! Library of derived programs. A change of denotation requires pointwise equality.
A reverse pass followed by another scan implements order-preserving maps and filters.
-/
namespace WM.Machine.Code

variable {Γ A B C W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {f g : Γ → A} {l : Γ → List A}

def castFun (p : Code W f) (h : ∀ x, f x = g x) : Code W g :=
  (funext h : f = g) ▸ p

@[simp] theorem time_castFun (p : Code W f) (h : ∀ x, f x = g x) (x : Γ) :
    (p.castFun h).time x = p.time x := by
  have e := funext h
  subst g
  rfl

abbrev arg : Code W (fun x : Γ => x) := .atom .pass

abbrev fst {p : Γ → A × B} (a : Code W p) : Code W (fun x => (p x).1) := a.seq (.atom .left)
abbrev snd {p : Γ → A × B} (a : Code W p) : Code W (fun x => (p x).2) := a.seq (.atom .right)
abbrev extend {g : Γ × A → B} (p : Code W f) (q : Code W g) :
    Code W (fun x => g (x, f x)) := (arg.pair p).seq q

abbrev unary {g : A → B} (p : Code W f) (op : Op W g) :
    Code W (fun x => g (f x)) := p.seq (.atom op)
abbrev binary {g : Γ → B} {h : A × B → C} (p : Code W f) (q : Code W g) (op : Op W h) :
    Code W (fun x => h (f x, g x)) := (p.pair q).seq (.atom op)

theorem foldCons (l : List A) :
    l.foldl (fun s x => x :: s) [] = l.reverse := by
  suffices ∀ init, l.foldl (fun s x => x :: s) init = l.reverse ++ init by
    simp [this]
  intro i
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => simp [ih]

def rev (ls : Code W l) : Code W (fun x => (l x).reverse) :=
  (ls.scan (.atom .nil)
    (f := fun p : Γ × List A × A => p.2.2 :: p.2.1)
    (arg.snd.snd.binary arg.snd.fst .cons)).castFun (fun _ => foldCons _)

theorem rev_le (ls : Code W l) (x : Γ) :
    ls.rev.time x ≤ ls.time x + 19 * (l x).length + 3 := by
  unfold rev
  rw [time_castFun]
  apply le_trans (scan_le _ _ _ x 13 (by intros; simp [arg, binary, fst, snd]))
  simp only [time_atom,WM.Machine.Op.steps]; omega

def map {b : Γ × A → B} (ls : Code W l) (body : Code W b) :
    Code W (fun x => (l x).map (fun a => b (x,a))) :=
  (ls.scan (.atom .nil)
    (f := fun p : Γ × List B × A => b (p.1,p.2.2) :: p.2.1)
    (((arg.fst.pair arg.snd.snd).seq body).binary arg.snd.fst .cons)).rev.castFun (by
      intro x
      change ((l x).foldl (fun s a => b (x,a) :: s) []).reverse = _
      rw [← List.foldl_map (f := fun a => b (x,a)) (g := fun s a => a :: s),
        foldCons, List.reverse_reverse])

theorem map_le {b : Γ × A → B} (ls : Code W l) (body : Code W b) (x : Γ) (k : ℕ)
    (h : ∀ a ∈ l x, body.time (x,a) ≤ k) :
    (ls.map body).time x ≤ ls.time x + (43 + k) * (l x).length + 6 := by
  unfold map
  rw [time_castFun]
  apply le_trans (rev_le _ x)
  have hlen : ((l x).foldl (fun s a => b (x,a) :: s) []).length = (l x).length := by
    rw [← List.foldl_map (f := fun a => b (x,a)) (g := fun s a => a :: s), foldCons,
      List.length_reverse, List.length_map]
  rw [hlen]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (scan_le _ _ _ x (18+k) ?_) _) _)
  · simp only [time_atom,WM.Machine.Op.steps, Nat.add_mul]
    omega
  · intro a ha t
    have := h a ha
    simp only [arg, fst, snd, binary, time_seq, time_pair, time_atom,WM.Machine.Op.steps]
    omega

def filter {b : Γ × A → Bool} (ls : Code W l) (body : Code W b) :
    Code W (fun x => (l x).filter (fun a => b (x,a))) :=
  (ls.scan (.atom .nil)
    (f := fun p : Γ × List A × A => if b (p.1,p.2.2) then p.2.2 :: p.2.1 else p.2.1)
    (.branch ((arg.fst.pair arg.snd.snd).seq body)
      (arg.snd.snd.binary arg.snd.fst .cons) arg.snd.fst)).rev.castFun (by
      intro x
      rw [← List.foldl_filter (p := fun a => b (x,a)) (f := fun s a => a :: s),
        foldCons, List.reverse_reverse])

theorem filter_le {b : Γ × A → Bool} (ls : Code W l) (body : Code W b) (x : Γ) (k : ℕ)
    (h : ∀ a ∈ l x, body.time (x,a) ≤ k) :
    (ls.filter body).time x ≤ ls.time x + (49 + k) * (l x).length + 6 := by
  unfold filter
  rw [time_castFun]
  apply le_trans (rev_le _ x)
  rw [← List.foldl_filter (p := fun a => b (x,a)) (f := fun s a => a :: s), foldCons,
    List.length_reverse]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (scan_le _ _ _ x (24+k) ?_) _) _)
  · have := List.length_filter_le (fun a => b (x,a)) (l x)
    simp only [time_atom,WM.Machine.Op.steps, Nat.add_mul]
    omega
  · intro a ha t
    have := h a ha
    simp only [arg, fst, snd, binary, time_seq, time_pair, time_atom,WM.Machine.Op.steps, time_branch]
    split <;> omega

def len (ls : Code W l) : Code W (fun x => (l x).length) :=
  (ls.scan (.atom .zeroI)
    (f := fun p : Γ × ℕ × A => p.2.1 + 1)
    (arg.snd.fst.binary (.atom .oneI) .plusI)).castFun (by
      intro x
      suffices ∀ (t : List A) (n : ℕ), t.foldl (fun k _ => k+1) n = n + t.length by
        simp [this]
      intro t n
      induction t generalizing n with
      | nil => rfl
      | cons a l ih => simp only [List.length_cons, List.foldl_cons, ih]; omega)

theorem len_le (ls : Code W l) (x : Γ) :
    ls.len.time x ≤ ls.time x + 15 * (l x).length + 3 := by
  unfold len
  rw [time_castFun]
  apply le_trans (scan_le _ _ _ x 9 (by intros; simp [arg, fst, snd, binary]))
  simp only [time_atom,WM.Machine.Op.steps]; omega

end WM.Machine.Code
