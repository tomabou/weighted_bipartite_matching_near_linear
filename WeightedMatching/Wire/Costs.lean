import WeightedMatching.Wire.Programs

/-! Costs of paths, queue summaries, and updating the leaf payload. -/
namespace WM.Wire.P
open Machine Machine.Code

variable {W : Type} [Field W] [LinearOrder W] [IsStrictOrderedRing W]

theorem mag_time (a : W) : mag.time a ≤ 11 := by
  unfold mag; rw [time_castFun]; scalar_time; split <;> omega

omit [IsStrictOrderedRing W] in
theorem queue_time (n : ℕ) (l : Layer W) (i : ℕ) : queue.time (n,l,i) ≤ 151*n+65 := by
  unfold queue; scalar_time
  have := Trie.P.get_time (W := W) n i l.2
  omega

omit [IsStrictOrderedRing W] in
theorem values_time (n : ℕ) (l : Layer W) (i : ℕ) : values.time (n,l,i) ≤ 151*n+80 := by
  unfold values; scalar_time
  have := queue_time n l i
  have := Trie.P.summary_time (W := W) (Wire.queue n l i)
  omega

omit [IsStrictOrderedRing W] in
theorem readLink_time (n : ℕ) (l : Layer W) (i : ℕ) : readLink.time (n,l,i) ≤ 151*n+72 := by
  unfold readLink; scalar_time
  have := Trie.P.get_time (W := W) n i l.1
  omega

omit [IsStrictOrderedRing W] in
theorem cmp_time (x : Hit W × Hit W) : cmp.time x ≤ 13 := by
  unfold cmp; scalar_time; omega

theorem absorb_time (a : Link W) (t : Tag W) : absorb.time (a,t) ≤ 70 := by
  unfold absorb; scalar_time
  have := mag_time a.2.1; omega

theorem convert_time (a : Link W) (r : Raw W) : convert.time (a,r) ≤ 67 := by
  unfold convert; rw [time_castFun]; scalar_time
  have := mag_time a.2.1
  cases r <;> simp only [Option.elim] <;> omega

omit [IsStrictOrderedRing W] in
theorem install_time (n : ℕ) (l : Layer W) (i : ℕ) (a : Link W) :
    install.time (n,l,i,a) ≤ 231*n+110 := by
  unfold install; scalar_time
  have := Trie.P.write_time (W := W) n i l.1 (some a)
  omega

theorem adjust_time (n : ℕ) (l : Layer W) (i : ℕ) (r : Raw W) :
    adjust.time (n,l,i,r) ≤ 801*n+460 := by
  let a := Wire.readLink n l i
  let s := Wire.convert a r
  let t := Wire.queue n l a.1
  let q := Trie.set Wire.choose n t i s
  have := readLink_time n l i
  have := queue_time n l a.1
  have := convert_time a r
  have := Trie.P.replace_time cmp cmp_time n i t s
  have := Trie.P.write_time (W := W) n a.1 l.2 (some q)
  dsimp only [a,t,s,q,Wire.choose] at *
  unfold adjust
  scalar_time
  omega

omit [IsStrictOrderedRing W] in
theorem blank_time {A : Type} (h : ℕ) (x : A) : (blank (W := W) h).time x ≤ 4*h+1 := by
  induction h with
  | zero => exact Nat.le_refl 1
  | succ h ih =>
    rw [blank]; simp only [Bank,time_pair,time_atom,WM.Machine.Op.steps]; omega

theorem atNode_time (h n : ℕ) (u : Bank W h) (i : ℕ) :
    (atNode h).time (n,u,i) ≤ (151*n+220)*h+3 := by
  induction h generalizing i with
  | zero => exact Nat.le_refl 3
  | succ h ih =>
    change Layer W × Bank W h at u
    obtain ⟨l,u⟩ := u
    have := readLink_time n l i
    let a := Wire.readLink n l i
    have := ih u a.1
    have := absorb_time a (Wire.atNode n u a.1)
    rw [atNode,Nat.mul_succ]; scalar_time; dsimp only [a] at *; omega

omit [IsStrictOrderedRing W] in
theorem winner_time (h : ℕ) (u : Bank W h) : (winner h).time u ≤ 4*h+14 := by
  induction h with
  | zero => exact Trie.P.summary_time u
  | succ h ih =>
    change Layer W × Bank W h at u
    rw [winner]; scalar_time
    have := ih u.2
    omega

omit [IsStrictOrderedRing W] in
theorem peek_time (h : ℕ) (u : Bank W h) : (peek h).time u ≤ 4*h+38 := by
  have := winner_time h u
  unfold peek; rw [time_castFun]; scalar_time
  cases Wire.winner u <;> simp only [Option.elim] <;> first | omega | (split <;> omega)

theorem write_time (h n : ℕ) (u : Bank W h) (i : ℕ) (r : Raw W) :
    (write h).time (n,u,i,r) ≤ (1103*n+755)*h+268*n+65 := by
  induction h generalizing i r with
  | zero =>
    rw [write,Nat.mul_zero,zero_add]
    exact Trie.P.replace_time cmp cmp_time _ _ _ _
  | succ h ih =>
    change Layer W × Bank W h at u
    obtain ⟨l,u⟩ := u
    let j := (Wire.readLink n l i).1
    let l' := Wire.adjust n l i r
    have := readLink_time n l i
    have := adjust_time n l i r
    have := values_time n l' j
    have := ih u j (Wire.values n l' j)
    rw [write,Nat.mul_succ]; scalar_time
    dsimp only [l',j] at *
    simp only [Bank,time_pair,time_seq,time_atom,WM.Machine.Op.steps]; omega

end WM.Wire.P
