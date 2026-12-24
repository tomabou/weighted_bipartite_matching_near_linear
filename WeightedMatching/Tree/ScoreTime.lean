import WeightedMatching.Tree.LinkTime

namespace WM.Tree.P
open Machine Machine.Code
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

theorem dropAt_time (t : Records W) (e : Arc W) :
    dropAt.time (t,e) ≤ 68*t.length+65 := by
  have h := val_time t (src e.1)
  have k := val_time t (dst e.1)
  unfold dropAt
  scalar_time
  unfold src dst at *
  omega

theorem mag_time (a : W) : mag.time a ≤ 12 := by
  unfold mag
  scalar_time
  split <;> omega

theorem measure_time (l : List (Arc W)) (t : Records W) (b : Bool) :
    measure.time (l,t,b) ≤ (68*t.length+155)*l.length+6 := by
  unfold measure
  apply le_trans (scan_le _ _ _ _ (68*t.length+149) ?_)
  · scalar_time
    simp only [Nat.add_mul]
    omega
  · intro e _ a
    have h := dropAt_time t e
    have k := mag_time ((if b then wt e.1 else 0) - K.dropAt t e)
    unfold wt at k
    scalar_time
    split_ifs at k ⊢ <;> omega

theorem evaluate_time (g : Charges W) (t : Records W) :
    evaluate.time (g,t) ≤ (34*t.length+65)*g.length+6 := by
  unfold evaluate
  apply le_trans (scan_le _ _ _ _ (34*t.length+59) ?_)
  · scalar_time
    simp only [Nat.add_mul]
    omega
  · intro z _ a
    have := val_time t z.1
    scalar_time
    omega

theorem negate_time (t : Records W) : negate.time t ≤ 73*t.length+7 := by
  unfold negate
  apply le_trans (map_le _ _ _ 30 ?_)
  · scalar_time; omega
  · intros; scalar_time; omega

theorem orient_time (t : Records W) (n d : W) : orient.time (t,n,d) ≤ 73*t.length+50 := by
  have := negate_time t
  unfold orient
  scalar_time
  split <;> omega

theorem assess_time (I : KernelIn W) (t : Records W) :
    assess.time (I,t) ≤ (68*t.length+155)*I.1.length + (34*t.length+65)*I.2.length
      + 73*t.length+100 := by
  have h := evaluate_time I.2 t
  have k := measure_time I.1 t false
  have j := orient_time t (K.evaluate I.2 t) (K.measure I.1 t false)
  unfold assess
  scalar_time
  omega

theorem better_time (a b : Candidate W) : better.time (a,b) ≤ 70 := by
  unfold better
  scalar_time
  split_ifs <;> omega

theorem winner_time (l : List (Candidate W)) : winner.time l ≤ 80*l.length+8 := by
  unfold winner
  apply le_trans (scan_le _ _ _ _ 74 ?_)
  · scalar_time; omega
  · intro b _ a
    have := better_time a b
    scalar_time
    omega

def testBound (I : KernelIn W) (v : List ℕ) :=
  (281*v.length+335)*I.1.length + (34*v.length+65)*I.2.length+128*v.length+155

theorem test_time (I : KernelIn W) (v : List ℕ) (e : Arc W) :
    test.time ((I,v),e) ≤ testBound I v := by
  have h := build_time I.1 v (some (number e.1))
  have k := assess_time I (K.build I.1 v (some (number e.1)))
  rw [build_length] at k
  unfold test testBound
  scalar_time
  unfold number at *
  simp only [Nat.add_mul,Nat.mul_assoc] at *
  omega

theorem directions_time (I : KernelIn W) (v : List ℕ) :
    directions.time (I,v) ≤ (123+testBound I v)*I.1.length+20 := by
  unfold directions
  rw [time_seq]
  apply le_trans (Nat.add_le_add_right
    (Nat.add_le_add (map_le _ _ _ _ (fun e _ => test_time I v e)) (winner_time _)) _)
  scalar_time
  simp only [List.length_map,Nat.add_mul]
  omega

end WM.Tree.P
