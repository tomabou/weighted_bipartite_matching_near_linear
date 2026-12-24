import WeightedMatching.Wire.Edit

/-! Addressing an arbitrary height. Height zero consists of the output
points. A change at height d uses only one branch of each lower layer.
-/
namespace WM.Wire
open Machine Trie

variable {W : Type} [Field W] [LinearOrder W]

abbrev Config (W : Type) := ℕ → ℕ → ℕ × W
def ports (n : ℕ) : {h : ℕ} → Bank W h → Config W
  | 0, _ => fun _ _ => (0,1)
  | _+1, (l,u) => fun d i =>
    match d with
    | 0 => let a := readLink n l i; (a.1,a.2.1)
    | d+1 => ports n u d i

def route (D : Config W) : ℕ → ℕ → ℕ × W
  | 0, i => (i,1)
  | d+1, i =>
    let b := D 0 i
    let c := route (fun k => D (k+1)) d b.1
    (c.1,b.2*c.2)

def touch (n h : ℕ) : (d : ℕ) → Bank W (h+1+d) → ℕ → Action W → Raw W → Bank W (h+1+d)
  | 0, s, i, x, r => edit n s i x r
  | d+1, (l,u), i, x, _ => (l,touch n h d u i x (values n l i))

def update (x : Action W) (b : ℕ × W) : ℕ × W :=
  x.elim (fun _ => b) (fun o => o.getD b)

variable {n h i j k d : ℕ} {x : Action W} {s : Bank W (h+1+d)} {R : Values W}

theorem Rep.touch (hu : Rep n s R) (hi : i < 2^n) (hx : ValidAction n x) (r : Raw W) :
    Rep n (Wire.touch n h d s i x r) (if d = 0 then patch R i r else R) := by
  induction d generalizing r R with
  | zero => exact hu.edit hi hx _
  | succ d ih =>
    change Layer W × Bank W (h+1+d) at s
    obtain ⟨l,u⟩ := s
    rw [Rep] at hu
    rw [Wire.touch,Rep,if_neg (Nat.succ_ne_zero _)]
    exact ⟨hu.1,(ih hu.2 (values n l i)).congr (fun j _ => by
      by_cases hd : d = 0 <;> by_cases hj : j = i <;> simp [hd,patch,hj])⟩

theorem at_rewire (hu : Rep n s R) (hi : i < 2^n) (hj : j < 2^n)
    (b : ℕ × W) (r : Raw W) : atNode n (touch n h d s i (.inr (some b)) r) j = atNode n s j := by
  induction d generalizing j r R with
  | zero =>
    rw [touch,at_edit s hi _ _ hj]
    split
    · subst j; rfl
    · rfl
  | succ d ih =>
    change Layer W × Bank W (h+1+d) at s
    obtain ⟨l,u⟩ := s
    rw [Rep] at hu
    rw [touch,atNode,atNode,ih hu.2 (hu.1.ok _ hj).1]

theorem ports_write (n : ℕ) (u : Bank W h) (i : ℕ) (r : Raw W) :
    ports n (write n u i r) = ports n u := by
  induction h generalizing i r with
  | zero => rfl
  | succ h ih =>
    change Layer W × Bank W h at u
    obtain ⟨l,u⟩ := u
    funext d j
    rw [write,ports,ports]
    cases d with
    | zero => rfl
    | succ d => simp only [ih]

theorem ports_edit (u : Bank W (h+1)) (hi : i < 2^n) (x : Action W) (r : Raw W)
    (k : ℕ) (hj : j < 2^n) : ports n (edit n u i x r) k j =
      if k = 0 ∧ j = i then update x (ports n u k j) else ports n u k j := by
  change Layer W × Bank W h at u
  obtain ⟨l,u⟩ := u
  simp only [edit,ports_write,write,changeCell,ports]
  cases k with
  | zero =>
    simp only [true_and,install_read _ _ hi hj,adjust_read]
    by_cases he : j = i
    · subst j
      simp only
      cases x <;> rfl
    · rw [if_neg he,if_neg he]
  | succ k => simp only [Nat.succ_ne_zero,false_and,if_false]

theorem ports_touch (s : Bank W (h+1+d)) (hi : i < 2^n) (x : Action W) (r : Raw W)
    (k : ℕ) (hj : j < 2^n) : ports n (touch n h d s i x r) k j =
      if k = d ∧ j = i then update x (ports n s k j) else ports n s k j := by
  induction d generalizing k r with
  | zero => exact ports_edit s hi _ _ _ hj
  | succ d ih =>
    change Layer W × Bank W (h+1+d) at s
    obtain ⟨l,u⟩ := s
    cases k with
    | zero => simp only [touch,ports,Nat.zero_ne_add_one,false_and,if_false]
    | succ k => simpa only [touch,ports,Nat.succ.injEq] using ih u (values n l i) k

end WM.Wire
