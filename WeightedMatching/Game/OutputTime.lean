import WeightedMatching.Game.OutputCode

namespace WM.Route.Game.P
open Trie Machine Machine.Code
noncomputable section

theorem attempts_time (x : Env) : attempts.time x ≤ 4140 := by
  have := rounds_time x
  unfold attempts
  simp only [arg,snd,binary,time_atom,WM.Machine.Op.steps,time_pair,time_seq,nat_time]
  omega

theorem keep_time (n : ℕ) (t : Mask) (e : Link) : keep.time ((n,t),e) ≤ 302*n+143 := by
  have := Trie.P.member_time n t e.1
  have := Trie.P.member_time n t e.2
  unfold keep; scalar_time; omega

theorem inner_time (n : ℕ) (v : List ℕ) (g : Links) :
    inner.time ((n,v),g) ≤ (382*n+211)*v.length + (302*n+225)*g.length+32 := by
  have := Trie.P.mask_time n v
  rw [inner,extend,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (filter_le _ _ _ (302*n+176) ?_) _) _)
  · scalar_time; ring_nf at *; omega
  · intro e _
    have := keep_time n (Trie.mask n v) e
    scalar_time; omega

theorem ground_time (x : Env) (z : ℕ) (v : List ℕ) (g : Links) :
    ground.time ((x,z),v,g) ≤
    400*(bits x+1)*(v.length+g.length)+14000 := by
  have := radius_time x
  have := inner_time (bits x) v g
  have := enum_time (W := ℝ) (Game.inner (bits x) v g)
  have : (Game.inner (bits x) v g).length ≤ g.length := List.length_filter_le _ _
  unfold ground
  simp only [arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps,time_pair,nat_time,bits] at *
  ring_nf at *; omega

theorem place_time (x : Env) (w u : List ℕ) (g : Links) (hu : u.length ≤ w.length) :
    place.time ((x,w,g),u) ≤ 1000*(bits x+1)*(w.length+g.length)+19000 := by
  have := ground_time x (tolerance x w) (difference (bits x) w u) g
  have := Trie.P.difference_time (bits x) w u
  have := len_le (W := ℝ) arg.fst.snd.fst ((x,w,g),u)
  have := attempts_time x
  have hh : (difference (bits x) w u).length ≤ w.length := List.length_filter_le _ _
  have := Nat.mul_le_mul_left (bits x) hh
  have := Nat.mul_le_mul_left (bits x) hu
  unfold place
  simp only [arg,fst,snd,binary,time_atom,WM.Machine.Op.steps,time_seq,time_pair,tolerance,bits] at *
  ring_nf at *; omega

theorem stop_time (x : Env) (w u : List ℕ) (g : Links) (hu : u.length ≤ w.length) :
    stop.time ((x,w,g),u) ≤ 30*w.length+60 := by
  have := len_le (W := ℝ) arg.fst.snd.fst ((x,w,g),u)
  have := len_le (W := ℝ) arg.snd ((x,w,g),u)
  unfold stop
  simp only [arg,fst,snd,binary,time_atom,WM.Machine.Op.steps,time_seq,time_pair,nat_time] at *
  omega

theorem lighter_time (n : ℕ) (w u : List ℕ) :
    lighter.time (n,w,u) ≤ 400*(n+1)*(w.length+u.length)+90 := by
  have := len_le (W := ℝ) arg.snd.snd (n,w,u)
  have := len_le (W := ℝ) arg.snd.fst (n,w,u)
  have := Trie.P.difference_time n w u
  apply le_trans (branch_sum _ _ _ _)
  simp only [arg,fst,snd,binary,time_atom,WM.Machine.Op.steps,time_seq,time_pair,nat_time] at *
  ring_nf at *; omega

theorem phase_time (x : Env) (w : List ℕ) (v : Certificate) :
    phase.time ((x,w),v) ≤ 400*(bits x+1)*(w.length+v.1.length+v.2.length)+100 := by
  have := Trie.P.difference_time (bits x) w v.1
  have := Trie.P.unique_time arg (c := 1) (fun _ => le_rfl) (bits x) v.2
  unfold phase
  simp only [arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps,time_pair,bits] at *
  ring_nf at *; omega

end
end WM.Route.Game.P
