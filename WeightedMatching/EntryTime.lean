import WeightedMatching.Entry

namespace WM.Program
open Machine Machine.Code

variable {W : Type} [AddCommGroup W] [One W] [Mul W] [Div W] [LinearOrder W]
variable {G : Instance W}

theorem mass_time (E : Edges W) : mass.time E ≤ 42 * E.length + 4 := by
  unfold mass
  apply le_trans (scan_le _ _ _ _ 36 ?_)
  · scalar_time; omega
  · intros
    unfold absCode
    scalar_time
    split <;> omega

theorem bonus_time (E : Edges W) : bonus.time E ≤ 42 * E.length + 14 := by
  have := mass_time E
  unfold bonus
  scalar_time
  omega

theorem highest_time (z : Config W) (E : Edges W) :
    highest.time (z,E) ≤ 110 * E.length + 6 := by
  unfold highest
  apply le_trans (scan_le _ _ _ _ 104 ?_)
  · scalar_time; omega
  · intros
    unfold highStep scoreCode
    scalar_time
    split_ifs <;> omega

theorem prepare_time (z : Config W) (E : Edges W) :
    prepare.time (z,E) ≤ 220 * E.length + 32 := by
  have hi := highest_time z E
  have hmap : (arg.fst.snd.map makeRow).time ((z,E), Algo.highest E (score z)) ≤
      110 * E.length + 11 := by
    apply le_trans (map_le _ _ _ 67 ?_)
    · scalar_time; omega
    · intros
      unfold makeRow scoreCode
      scalar_time
      split <;> omega
  simp only [arg,fst,snd] at hmap
  unfold prepare
  scalar_time
  omega

theorem fuel_time (x : Input W) : fuel.time x ≤ 15 * x.2.length + 40 := by
  have hi := len_le (arg.snd (Γ := Input W) (W := W)) x
  unfold fuel minI
  simp only [time_castFun, time_seq, time_branch, time_atom,WM.Machine.Op.steps, binary, time_pair, arg, fst, snd] at *
  split_ifs <;> omega

end WM.Program
