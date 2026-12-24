import WeightedMatching.Scans

namespace WM.Program
open Machine Machine.Code

variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

/-- Expand just the constant-size code, keeping costs of nested scans visible. -/
macro "scalar_time" : tactic =>
  `(tactic| simp only [arg, fst, snd, unary, binary, extend, time_seq, time_pair, time_atom,WM.Machine.Op.steps,
      time_branch, time_inl, time_inr, time_caseOpt, time_caseSum])

theorem covered_time (M : Edges W) (u : ℕ) :
    covered.time (M,u) ≤ 36 * M.length + 6 := by
  unfold covered
  apply le_trans (scan_le _ _ _ _ 30 ?_)
  · scalar_time; omega
  · intros; scalar_time; omega

theorem mate_time (M : Edges W) (v : ℕ) :
    mate.time (M,v) ≤ 36 * M.length + 6 := by
  unfold mate
  apply le_trans (scan_le _ _ _ _ 30 ?_)
  · scalar_time; omega
  · intros; scalar_time; split <;> omega

theorem removeAt_time (M : Edges W) (v : ℕ) :
    removeAt.time (M,v) ≤ 70 * M.length + 9 := by
  unfold removeAt
  apply le_trans (filter_le _ _ _ 21 ?_)
  · scalar_time; omega
  · intros; scalar_time; omega

theorem resetRow_time (M : Edges W) (s : Phase W) (r : Row W) :
    resetRow.time ((M,s),r) ≤ 36 * M.length + 48 := by
  have := covered_time M (src r.1)
  unfold resetRow
  scalar_time
  unfold src at *
  split <;> omega

theorem reset_time (M : Edges W) (s : Phase W) :
    reset.time (M,s) ≤ (91 + 36 * M.length) * s.2.length + 17 := by
  unfold reset
  rw [time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (map_le _ _ _ _ (fun a _ => resetRow_time M s a)) _) _)
  scalar_time
  rw [show 43 + (36 * M.length + 48) = 91 + 36 * M.length by omega]
  omega

theorem grow_time (m : Edge W) (Q : Edges W) (s : Phase W) :
    grow.time (m,Q,s) ≤ 150 * s.2.length + 23 := by
  unfold grow
  rw [time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (map_le _ _ _ 107 ?_) _) _)
  · scalar_time; omega
  · intros
    unfold extendRow
    scalar_time
    split <;> omega

theorem select_time (a : Option (Row W)) (r : Row W) :
    select.time (a,r) ≤ 74 := by
  unfold select eligible prefer
  scalar_time
  cases a <;> simp only [Option.elim] <;> split_ifs <;> omega

theorem closest_time (rs : List (Row W)) :
    closest.time rs ≤ 84 * rs.length + 4 := by
  unfold closest
  apply le_trans (scan_le _ _ _ _ 78 ?_)
  · scalar_time; omega
  · intro r _ a
    have := select_time a r
    scalar_time
    omega

theorem shift_time (d : W) (s : Phase W) :
    shift.time (d,s) ≤ 126 * s.2.length + 23 := by
  unfold shift
  rw [time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (map_le _ _ _ 83 ?_) _) _)
  · scalar_time; omega
  · intros
    unfold updateRow
    scalar_time
    split_ifs <;> omega

end WM.Program
