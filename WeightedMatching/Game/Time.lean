import WeightedMatching.Game.Programs

namespace WM.Route.Game.P
open Machine Machine.Code Trie
noncomputable section

theorem fill_time (w a l : List ℕ) : fill.time ((w,a),l) ≤
    15*w.length+53*a.length+100*l.length+120 := by
  have := splitAt_time (W := ℝ) (w.length/2-a.length) l
  have := len_le (W := ℝ) arg.fst.fst ((w,a),l)
  have := len_le (W := ℝ) arg.fst.snd ((w,a),l)
  have := append_le (W := ℝ) arg.fst.fst.snd arg.snd.fst
    (((w,a),l),l.take (w.length/2-a.length),l.drop (w.length/2-a.length))
  unfold fill
  simp only [arg,fst,snd,binary,extend,time_pair,time_seq,time_atom,WM.Machine.Op.steps,nat_time] at *
  omega

theorem pad_time (n : ℕ) (w a : List ℕ) :
    pad.time (n,w,a) ≤ 400*(n+1)*(w.length+a.length+1) := by
  have := Trie.P.difference_time n w a
  have := fill_time w a (difference n w a)
  have hh : (difference n w a).length ≤ w.length := List.length_filter_le _ _
  unfold pad; scalar_time; ring_nf at *; omega

theorem force_time (p : Phase) : force.time p ≤ 38*p.1.length+13 := by
  apply le_trans (append_le _ _ _)
  scalar_time; omega

theorem present_time (n : ℕ) (w : List ℕ) (p : Proposal)
    (h : p.elim List.length (fun z => (Game.force z).length) ≤ w.length) :
    present.time ((n,w),p) ≤ 900*(n+1)*(w.length+1) := by
  unfold present; scalar_time
  cases p with
  | inl a =>
    have := pad_time n w a
    simp only [Sum.elim] at h ⊢
    have := Nat.mul_le_mul_left n h
    ring_nf at *; omega
  | inr z =>
    have := pad_time n w (Game.force z)
    have := force_time z
    simp only [Sum.elim] at h ⊢
    have := Nat.mul_le_mul_left n h
    have hz : z.1.length ≤ w.length := by rw [Game.force,List.length_append] at h; omega
    ring_nf at *; omega

theorem follow_time (n : ℕ) (a : List ℕ) (m : Links) :
    follow.time ((n,a),m) ≤ (382*n+211)*a.length+(151*n+130)*m.length+30 := by
  have := Trie.P.mask_time n a
  rw [follow,extend,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (filter_le _ _ _ (151*n+81) ?_) _) _)
  · scalar_time; ring_nf at *; omega
  · intro e _
    have := Trie.P.member_time n (mask n a) e.1
    scalar_time; omega

theorem expand_time (n : ℕ) (a : List ℕ) (m : Links) :
    expand.time ((n,a),m) ≤ (382*n+249)*a.length+(151*n+178)*m.length+55 := by
  have := follow_time n a m
  have hh : (Game.follow n a m).length ≤ m.length := List.length_filter_le _ _
  apply le_trans (append_le _ _ _)
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
    (map_le _ _ _ 5 (by intros; scalar_time; omega)) _) _) _)
  scalar_time; ring_nf at *; omega

theorem more_time (a : ℕ) (p : Phase) : more.time (a,p) ≤ 45 := by
  unfold more; simp only [arg,fst,snd,unary,binary,time_pair,time_seq,time_atom,WM.Machine.Op.steps,nat_time]; decide

theorem revise_time (n a : ℕ) (p : Phase) (m : Links) :
    revise.time ((n,a),p,m) ≤ (382*n+249)*p.2.1.length+(151*n+178)*m.length+180 := by
  have := more_time a p
  have := expand_time n p.2.1 m
  unfold revise; scalar_time; split <;> omega

theorem respond_time (x : Env) (s : State) (p : Message) (m : Links) :
    respond.time ((x,s),p,m) ≤
      (382*bits x+249)*(p.2.elim 0 fun v => v.2.1.length)+(151*bits x+216)*m.length+300 := by
  have := append_le (W := ℝ) arg.snd.snd arg.fst.snd.fst ((x,s),p,m)
  unfold respond
  rw [time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right this _) _)
  scalar_time
  cases p.2 with
  | none => simp only [Option.elim_none]; ring_nf; omega
  | some v =>
    have := revise_time (bits x) (rate x) v m
    simp only [Option.elim_some,bits,rate] at *
    ring_nf at *; omega

variable {F : Finder}

theorem consult_time (p : Code ℝ F) (x : Env) (w : List ℕ) (s : State) :
    (consult p).time (x,w,s) ≤ p.time (x,w,s.1)+35 := by
  unfold consult; scalar_time; cases s.2 <;> simp only [Option.elim] <;> omega

theorem request_time (p : Code ℝ F) (x : Env) (w : List ℕ) (s : State)
    (h : (s.2.elim (F (x,w,s.1)) Sum.inr).elim List.length
      (fun z => (Game.force z).length) ≤ w.length) :
    (request p).time (x,w,s) ≤ p.time (x,w,s.1)+950*(bits x+1)*(w.length+1) := by
  have := consult_time p x w s
  have := present_time (bits x) w _ h
  unfold request; scalar_time; unfold bits at *; ring_nf at *; omega

end
end WM.Route.Game.P
