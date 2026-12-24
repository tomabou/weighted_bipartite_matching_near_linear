import WeightedMatching.Wire.Winner

/-! Editing links without changing past readouts. The new offset is in
the units of the child. Only new increments see the changed coefficient. -/
namespace WM.Wire
open Machine Trie

abbrev Action (W : Type) := W ⊕ Option (ℕ × W)
variable {W : Type} [Field W] [LinearOrder W]

def ValidAction (n : ℕ) (x : Action W) := ∀ j b, x = .inr (some (j,b)) → j < 2^n ∧ b ≠ 0

def desired (x : Action W) (t : Tag W) : Tag W :=
  x.elim (fun a => (t.1+a,t.2+|a|)) fun o => o.elim (0,0) (fun _ => t)

def target (x : Action W) (a : Link W) : ℕ × W :=
  x.elim (fun _ => (a.1,a.2.1)) (fun o => o.getD (a.1,a.2.1))

def compensate (b : ℕ × W) (t w : Tag W) : Link W :=
  (b.1,b.2,t.1-b.2*w.1,t.2-|b.2| * w.2)

variable {h n i : ℕ}

def editLink (n : ℕ) (l : Layer W) (u : Bank W h) (i : ℕ) (x : Action W) : Link W :=
  let a := readLink n l i
  let b := target x a
  let t := desired x (absorb a (atNode n u a.1))
  compensate b t (atNode n u b.1)

def changeCell (n : ℕ) (s : Bank W (h+1)) (i : ℕ) (a : Link W) : Bank W (h+1) :=
  let t : Layer W × Bank W h := s
  (install n t.1 i a,t.2)

def edit (n : ℕ) (s : Bank W (h+1)) (i : ℕ) (x : Action W) (r : Raw W) : Bank W (h+1) :=
  let p : Layer W × Bank W h := s
  let a := editLink n p.1 p.2 i x
  changeCell n (write n s i none) i a |> fun t => write n t i r

variable {s : Bank W (h+1)} {l : Layer W} {u : Bank W h}
    {R : Values W} {x : Action W} {a : Link W}

omit [LinearOrder W] in
theorem target_ok (ha : Ok n a) (hx : ValidAction n x) :
    (target x a).1 < 2^n ∧ (target x a).2 ≠ 0 := by
  rcases x with y | (_ | ⟨j,b⟩)
  · exact ha
  · exact ha
  · exact hx j b rfl

theorem editLink_ok (hl : LayerRep n l R) (u : Bank W h) (hi : i < 2^n) (hx : ValidAction n x) :
    Ok n (editLink n l u i x) := target_ok (hl.ok _ hi) hx

theorem absorb_compensate (b : ℕ × W) (t w : Tag W) : absorb (compensate b t w) w = t := by
  simp [absorb,compensate]

theorem Rep.change (hu : Rep n s R) (hi : i < 2^n) (hr : R i = none) (ha : Ok n a) :
    Rep n (changeCell n s i a) R := by
  change Layer W × Bank W h at s
  obtain ⟨l,u⟩ := s
  rw [Rep] at hu
  exact ⟨hu.1.install hi hr ha,hu.2⟩

theorem Rep.edit (hu : Rep n s R) (hi : i < 2^n) (hx : ValidAction n x) (r : Raw W) :
    Rep n (Wire.edit n s i x r) (patch R i r) := by
  change Layer W × Bank W h at s
  obtain ⟨l,u⟩ := s
  have hl := hu
  rw [Rep] at hl
  have h₁ := (hu.write hi none).change hi (by simp [patch]) (editLink_ok hl.1 u hi hx)
  exact (h₁.write hi r).congr fun j _ => by by_cases z : j = i <;> simp [patch,z]

theorem at_edit (s : Bank W (h+1)) (hi : i < 2^n) (x : Action W) (r : Raw W)
    {j : ℕ} (hj : j < 2^n) : atNode n (edit n s i x r) j =
      if j = i then desired x (atNode n s i) else atNode n s j := by
  change Layer W × Bank W h at s
  obtain ⟨l,u⟩ := s
  simp only [edit,at_write,write,changeCell,atNode,install_read _ _ hi hj,adjust_read]
  split
  · unfold editLink
    exact absorb_compensate _ _ _
  · rfl

end WM.Wire
