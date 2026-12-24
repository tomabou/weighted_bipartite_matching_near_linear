import WeightedMatching.Wire.Layout

/-! Replacing a queue payload and propagating its new maximum. -/
namespace WM.Wire
open Machine Trie

variable {W : Type} [Field W] [LinearOrder W]
variable {n h : ℕ} {l : Layer W} {u : Bank W h} {R T : Values W} {i j : ℕ} {a : Link W}

def patch {A : Type} (R : ℕ → A) (i : ℕ) (r : A) : ℕ → A := fun j => if j = i then r else R j

omit [LinearOrder W] in
theorem install_read (l : Layer W) (a : Link W) (hi : i < 2^n) (hj : j < 2^n) :
    readLink n (install n l i a) j = if j = i then a else readLink n l j := by
  simp only [readLink,install,lookup,get_set _ _ _ hi hj]
  split <;> rfl

theorem adjust_read (n : ℕ) (l : Layer W) (i j : ℕ) (r : Raw W) :
    readLink n (adjust n l i r) j = readLink n l j := rfl

theorem adjust_queue (hl : LayerRep n l R) (hi : i < 2^n) (hj : j < 2^n) (r : Raw W) :
    queue n (adjust n l i r) j =
      if j = (readLink n l i).1 then
        Trie.set choose n (queue n l j) i (convert (readLink n l i) r)
      else queue n l j := by
  simp only [queue,adjust,lookup,get_set _ _ _ (hl.ok _ hi).1 hj]
  split
  · subst j; rfl
  · rfl

theorem LayerRep.install (hl : LayerRep n l R) (hi : i < 2^n) (hr : R i = none) (ha : Ok n a) :
    LayerRep n (Wire.install n l i a) R := by
  refine ⟨fun k hk => ?_,hl.built,fun j hj k hk => ?_⟩
  · rw [install_read l a hi hk]
    split
    · exact ha
    · exact hl.ok _ hk
  · rw [install_read l a hi hk]
    change get n (queue n l j) k = _
    rw [hl.entry _ hj _ hk]
    by_cases he : k = i
    · subst k; simp [hr,convert]
    · rw [if_neg he]

theorem LayerRep.adjust (hl : LayerRep n l R) (hi : i < 2^n) (r : Raw W) :
    LayerRep n (Wire.adjust n l i r) (patch R i r) := by
  refine ⟨hl.ok,fun j hj => ?_,fun j hj k hk => ?_⟩
  · rw [adjust_queue hl hi hj]
    split
    · exact (hl.built j hj).set _ _
    · exact hl.built _ hj
  · rw [adjust_queue hl hi hj,adjust_read]
    by_cases hki : k = i
    · subst k
      rw [patch,if_pos rfl]
      split
      · subst j
        rw [get_set_self,if_pos rfl]
      · rename_i hne
        rw [hl.entry _ hj _ hk,if_neg (Ne.symm hne),if_neg (Ne.symm hne)]
    · rw [patch,if_neg hki]
      split
      · rw [get_set_ne _ _ _ hi hk hki,hl.entry _ hj _ hk]
      · exact hl.entry _ hj _ hk

theorem Rep.congr (hu : Rep n u R) (he : ∀ i < 2^n, R i = T i) : Rep n u T := by
  cases h with
  | zero =>
    rw [Rep] at *
    exact ⟨hu.1,fun i hi => (hu.2 i hi).trans (he i hi)⟩
  | succ h =>
    change Layer W × Bank W h at u
    obtain ⟨l,u⟩ := u
    rw [Rep] at *
    exact ⟨⟨hu.1.ok,hu.1.built,fun j hj i hi => by rw [hu.1.entry _ hj _ hi,he _ hi]⟩,hu.2⟩

theorem Rep.write (hu : Rep n u R) (hi : i < 2^n) (r : Raw W) :
    Rep n (Wire.write n u i r) (patch R i r) := by
  induction h generalizing R i r with
  | zero =>
    rw [Rep] at hu
    rw [Wire.write,Rep]
    refine ⟨hu.1.set _ _,fun j hj => ?_⟩
    rw [get_set _ _ _ hi hj,hu.2 _ hj,patch]
  | succ h ih =>
    change Layer W × Bank W h at u
    obtain ⟨l,u⟩ := u
    rw [Rep] at hu
    rw [Wire.write,Rep]
    refine ⟨hu.1.adjust hi r,(ih hu.2 (hu.1.ok _ hi).1 _).congr ?_⟩
    intro j hj
    rw [patch]
    split
    · subst j; rfl
    · rename_i hn
      simp only [values,adjust_queue hu.1 hi hj,if_neg hn]

theorem at_write (n : ℕ) (u : Bank W h) (i j : ℕ) (r : Raw W) :
    atNode n (write n u i r) j = atNode n u j := by
  induction h generalizing i j r with
  | zero => rfl
  | succ h ih =>
    change Layer W × Bank W h at u
    obtain ⟨l,u⟩ := u
    rw [write,atNode,atNode,adjust_read,ih]

end WM.Wire
