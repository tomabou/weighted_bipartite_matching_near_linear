import WeightedMatching.Protect.Programs

namespace WM.Protect.P
open Scale Robust Lift Expansion Machine Machine.Code Trie Tree
noncomputable section

theorem lift_time (a : Label) : liftEdge.time a ≤ 51 := by
  unfold liftEdge; scalar_time; omega

theorem width_time (x : Task) (i : ℕ) : width.time (x,i) ≤ 18*x.1.2.1 + 18*i + 150 := by
  have := powTwo_time (W := ℝ) i
  have := powTwo_time (W := ℝ) x.1.2.1
  have := theta_time x.2.2
  unfold width; scalar_time; rw [powW_time]; omega

theorem build_time (x : Task) (T : ℝ) : build.time (x,T) ≤ 98*x.2.2.length + 70 := by
  have ht := theta_time x.2.2
  unfold build
  rw [time_pair,time_pair,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.add_le_add_left (map_le _ _ _ 55 ?_) _) _) _) _) _) _)
  · scalar_time; omega
  · intro a _
    have := lift_time a
    scalar_time; omega

theorem remaining_time (s : Schedule) (m : ℕ) : remaining.time (s,m) ≤ 176 := by
  unfold remaining
  simp only [nat_time,arg,fst,snd,binary,time_seq,time_pair,time_atom,WM.Machine.Op.steps]
  omega

theorem keep_time (c : ℕ) (a b : Pick) : keep.time (c,a,b) ≤ 15*cap b+64 := by
  have ht := len_le (W := ℝ) arg.snd.snd.snd.fst (c,a,b)
  unfold keep cap
  simp only [arg,fst,snd,unary,binary,time_seq,time_pair,time_atom,WM.Machine.Op.steps,time_branch] at ht ⊢
  split <;> omega

theorem loopCount_time (x : InputT) : loopCount.time x ≤ 420*x.1.1.2.1+126 := by
  have := range_time (W := ℝ) (12*x.1.1.2.1+1)
  unfold loopCount
  scalar_time; rw [nat_time]; omega

theorem result_time (x : FirstOut) (d : Pick) : result.time (x,d) ≤ 86*x.2.1.length+50 := by
  unfold result
  rw [time_pair,time_pair _ _ (x,d)]
  scalar_time
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_right (append_le _ _ _) _) _) _) _)
  rw [List.length_map]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (map_le _ _ _ 5 ?_) _) _) _) _) _) _) _)
  · simp only [time_seq,time_atom,WM.Machine.Op.steps]; omega
  · intros; scalar_time; omega

theorem cap_trial (F : UnitPrice) (x : Task) (i : ℕ) :
    cap (Protect.runTrial F x i) ≤ x.2.2.length := by
  simp only [cap,Protect.runTrial,Protect.score,List.length_map]
  apply (List.length_filter_le _ _).trans
  rw [List.length_map]

variable {ι : Type} [DecidableEq ι] {G : Net ι ℕ} {a b l : List ι} {vs : VS}
  {n L N k A C : ℕ} {θ : ℝ} {F : UnitPrice} {p : Code ℝ F} {y : Vec ℕ}

theorem params_le (h : Data G l vs n L N k) (C : ℕ) :
    N ≤ charge n C N k ∧ L ≤ charge n C N k ∧
    (n+1)*(l.length+1) ≤ charge n C N k := by
  have hb := le_size N k
  have he : l.length ≤ N := by have := h.cover; omega
  have hh := h.bits
  refine ⟨hb.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))),?_,?_⟩
  · apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    omega
  · exact Nat.mul_le_mul (by omega) (by omega)

end
end WM.Protect.P
