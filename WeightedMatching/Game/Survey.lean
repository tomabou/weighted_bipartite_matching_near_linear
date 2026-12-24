import WeightedMatching.Game.SurveyTime
namespace WM.Route.Game.P
open Machine Machine.Code
noncomputable section

variable {H : Tester} {p : Code ℝ H} {x : Env} {w u : List ℕ} {g : Links}
  {i b c : ℕ} {s : Proposal}

theorem peel_spec (h : Removed x w g i u) (hw : InputOK x w g)
    (hb : w.length ≤ b) (hp : checks p x b c) :
    Sound x w g (i+1) (Game.peel H (x,w,g) u) ∧
    (peel p).time ((x,w,g),u) ≤ runPrice x c*w.length := by
  have he := h.left hw
  have hu : u.length ≤ w.length := by omega
  have := stop_time x w u g hu
  have := h.cost hw c
  unfold peel Game.peel
  simp only [time_branch,decide_eq_true_eq]
  split
  · next hx => exact ⟨h.freeze hx,by scalar_time; ring_nf at *; omega⟩
  · next hx =>
    obtain ⟨ht,hh⟩ := hp _ (h.common hw) (by omega) (h.allow hw)
    have := result_time h hw (lt_of_not_ge hx) ht
    have := place_time x w u g hu
    refine ⟨h.next hw (lt_of_not_ge hx) ht,?_⟩
    unfold extract; scalar_time; ring_nf at *; omega

theorem sweep_spec (hs : Sound x w g i s) (hw : InputOK x w g)
    (hb : w.length ≤ b) (hp : checks p x b c) :
    Sound x w g (i+1) (Game.sweep H (x,w,g) s) ∧
    (sweep p).time ((x,w,g),s) ≤ runPrice x c*w.length+20 := by
  cases s with
  | inl u =>
    obtain ⟨he,ht⟩ := peel_spec hs hw hb hp
    exact ⟨he,by unfold sweep; scalar_time; simp only [Sum.elim]; omega⟩
  | inr => exact ⟨hs,by unfold sweep; scalar_time; simp only [Sum.elim]; omega⟩

theorem reply_time_bound (hs : Sound x w g i s) :
    replyTo.time ((x,w,g),s) ≤ 800*(bits x+1)*w.length+125 := by
  unfold replyTo
  cases s with
  | inl u =>
    change Removed x w g i u at hs
    have hu := hs.size
    have := Nat.mul_le_mul_left (bits x) (show u.length ≤ w.length by omega)
    have := lighter_time (bits x) w u
    scalar_time; simp only [Sum.elim]; unfold bits at *; ring_nf at *; omega
  | inr => scalar_time; simp only [Sum.elim]; omega

theorem survey_spec (hx : Setting x) (hp : checks p x b c) : Finds (survey p) x b (findPrice x c) := by
  intro w hs hb i hi g hg
  have hw : InputOK x w g := ⟨hx,hs,⟨i,hi,hg⟩⟩
  obtain ⟨he,ht⟩ := times_spec (Γ := Survey) (arg.fst.seq attempts) ((atom .nil).inl)
    (sweep p) (x,w,g) (Sound x w g) (runPrice x c*w.length+20)
    (init_sound x w g) (fun _ _ _ h => sweep_spec h hw hb hp)
  have hf := reply_time_bound he
  have := attempts_time x
  have := hs.pos
  have := Nat.le_mul_of_pos_right (Game.attempts x) (show 0 < w.length by omega)
  refine ⟨he.final hw,?_⟩
  unfold survey findPrice
  simp only [arg,fst,time_atom,WM.Machine.Op.steps,time_seq,time_inl,extend,time_pair] at ht ⊢
  ring_nf at *; omega

end
end WM.Route.Game.P
