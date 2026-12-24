import WeightedMatching.Wire.Control

namespace WM.Wire.P
open Machine Machine.Code

variable {W : Type} [Field W] [LinearOrder W] [IsStrictOrderedRing W]

theorem desired_time (x : Action W) (t : Tag W) : desired.time (x,t) ≤ 56 := by
  unfold desired; scalar_time
  cases x with
  | inl x => simp only [Sum.elim]; have := mag_time x; omega
  | inr o => cases o <;> simp only [Sum.elim,Option.elim] <;> omega

omit [IsStrictOrderedRing W] in
theorem target_time (x : Action W) (a : Link W) : target.time (x,a) ≤ 30 := by
  unfold target; scalar_time
  cases x <;> simp only [Sum.elim] <;> omega

theorem compensate_time (b : ℕ × W) (t w : Tag W) : compensate.time (b,t,w) ≤ 81 := by
  unfold compensate; scalar_time
  have := mag_time b.2; omega

theorem editLink_time (h n : ℕ) (s : Bank W (h+1)) (i : ℕ) (x : Action W) (r : Raw W) :
    (editLink h).time (n,s,i,x,r) ≤ (302*n+440)*h+302*n+600 := by
  change Layer W × Bank W h at s
  obtain ⟨l,u⟩ := s
  let a := Wire.readLink n l i
  let b := Wire.target x a
  let t := Wire.atNode n (h := h+1) (l,u) i
  let w := Wire.atNode n u b.1
  have := readLink_time n l i
  have := target_time x a
  have := atNode_time (h+1) n (l,u) i
  have := atNode_time h n u b.1
  have := desired_time x t
  have := compensate_time b (Wire.desired x t) w
  unfold editLink
  scalar_time
  simp only [b,a,w,t,Nat.mul_succ,Nat.add_mul,Nat.mul_assoc] at *
  omega

omit [IsStrictOrderedRing W] in
theorem changeCell_time (h n : ℕ) (s : Bank W (h+1)) (i : ℕ) (a : Link W) :
    (changeCell h).time (n,s,i,a) ≤ 231*n+140 := by
  change Layer W × Bank W h at s
  obtain ⟨l,u⟩ := s
  have := install_time n l i a
  unfold changeCell
  simp only [Bank,time_pair]
  scalar_time
  omega

theorem edit_time (h n : ℕ) (s : Bank W (h+1)) (i : ℕ) (x : Action W) (r : Raw W) :
    (edit h).time (n,s,i,x,r) ≤ (2508*n+1950)*h+3275*n+2500 := by
  let a := Wire.editLink n s.1 s.2 i x
  let t := Wire.write n s i none
  have := editLink_time h n s i x r
  have := write_time (h+1) n s i none
  have := changeCell_time h n t i a
  have := write_time (h+1) n (Wire.changeCell n t i a) i r
  unfold edit
  scalar_time
  simp only [t,a,Nat.mul_succ,Nat.add_mul,Nat.mul_assoc] at *
  omega

end WM.Wire.P
