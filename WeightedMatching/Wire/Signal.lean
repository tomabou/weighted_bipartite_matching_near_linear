import WeightedMatching.Wire.Depth
import Mathlib.Tactic.Ring

namespace WM.Wire
variable {W : Type} [Field W] [LinearOrder W] [IsStrictOrderedRing W]

def bump (t : Tag W) (x : W) : Tag W := (t.1+x,t.2+|x|)

theorem absorb_bump (a : Link W) (t : Tag W) (x : W) :
    absorb a (bump t x) = bump (absorb a t) (a.2.1 * x) := by
  simp only [absorb,bump,mul_add,add_assoc,abs_mul]

variable {n h i j d : ℕ} {s : Bank W (h+1+d)} {R : Values W}

/-- Exact readouts, including direct (length zero) input. -/
theorem at_touch (hu : Rep n s R) (hi : i < 2^n) (hj : j < 2^n)
    (x : W) (r : Raw W) : atNode n (touch n h d s i (.inl x) r) j =
    if (route (ports n s) d j).1 = i then bump (atNode n s j) ((route (ports n s) d j).2*x)
    else atNode n s j := by
  induction d generalizing j r R with
  | zero =>
    rw [touch,at_edit s hi _ _ hj,route,one_mul]
    split
    · subst j; rfl
    · rfl
  | succ d ih =>
    change Layer W × Bank W (h+1+d) at s
    obtain ⟨l,u⟩ := s
    rw [Rep] at hu
    rw [touch,atNode,atNode,ih hu.2 (hu.1.ok _ hj).1,route]
    simp only [ports,mul_assoc]
    split
    · exact absorb_bump _ _ _
    · rfl

omit [IsStrictOrderedRing W] in
theorem zero_counter (n h i : ℕ) : atNode n (blank W h) i = (0,0) := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    simp [blank,atNode,ih,readLink,Trie.lookup,nilLink,absorb]

omit [IsStrictOrderedRing W] [LinearOrder W] in
theorem route_blank (n h : ℕ) (k : ℕ) (i : ℕ) : ports n (blank W h) k i = (0,1) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    cases k <;> simp [blank,ports,readLink,Trie.lookup,nilLink,ih]

omit [IsStrictOrderedRing W] in
theorem clear (s : Bank W (h+1)) (hi : i < 2^n) (hj : j < 2^n) (r : Raw W) :
    atNode n (edit n s i (.inr none) r) j = if j = i then (0,0) else atNode n s j :=
  at_edit s hi _ _ hj

end WM.Wire
