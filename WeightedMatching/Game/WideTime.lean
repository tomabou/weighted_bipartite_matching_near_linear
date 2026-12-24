import WeightedMatching.Game.WideCode
namespace WM.Route.Game
open Machine Machine.Code
noncomputable section

variable {x : Env} {a : Arena} {b c m : ℕ} {u : Task} {t : Slice}
  {F : Finder} {p : Code ℝ F}

theorem Wide.small (h : Wide x a b u m) : 2^u.2.1 ≤ pieces x := by
  rw [h.power,pieces,pow_two]
  exact Nat.le_mul_of_pos_left _ (by unfold width; positivity)

theorem Wide.cost (h : Wide x a b u m) (hs : Sliced u m u.2.1 t) (c : ℕ) :
    meetCost ((child x,u.1),t.1) c ≤ (rounds x+1)*(2*budget x a c) := by
  refine Nat.mul_le_mul_left _ ?_
  simp only [perTick,budget,hs.len,hs.flat,h.same]
  have := fee_mono a h.small
  change fee a (2^u.2.1) + (c + 6000*(bits x+1))*(u.2.2.length+2^u.2.1+1) + 1000 ≤ _
  have hl : u.2.2.length+2^u.2.1+1 ≤ 2*((nodes a).length+1) :=
    by have := h.lower.2; have := h.size; omega
  have := Nat.mul_le_mul_left (c+6000*(bits x+1)) hl
  ring_nf at *; omega

namespace P

theorem combine_spec (h : Wide x a b u m) (hs : Sliced u m u.2.1 t)
    (hz : a.2.2 ≤ (Game.nodes a).length) (hp : Finds p (Game.child x) b c) :
    TrialOK x a (Game.combine F x u t) ∧
      (combine p).time ((x,u),t) ≤ 4*(Game.rounds x+1)*budget x a c := by
  obtain ⟨hg,hw⟩ := h.members hs
  obtain ⟨he,ht⟩ := meet_spec h.valid.ok hw hp hg
  have hh := ht.trans (h.cost hs c)
  have := child_time x
  have hv := budget_ge x a c
  have := rounds_pos x
  have hr := Nat.mul_le_mul_left (Game.rounds x) hv
  unfold combine Game.combine; scalar_time
  cases hj : Game.meet F ((Game.child x,u.1),t.1) with
  | inl r =>
    rw [hj] at he
    change Batch _ _ _ _ _ _ _ at he
    have hl : r.2.length ≤ Game.rounds x*(2*(Game.nodes a).length) := by
      apply he.small.2.trans
      rw [h.same]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hz)
    have := close_time (u.2.2,t.2) r
    exact ⟨h.win hs he,by ring_nf at *; omega⟩
  | inr z =>
    rw [hj] at he
    have := close_cut (u.2.2,t.2) z
    have hc : Separated u.1 z := he
    rw [h.same] at hc
    exact ⟨hc,by ring_nf at *; omega⟩

theorem wide_spec (h : Wide x a b u m)
    (hz : a.2.2 ≤ (Game.nodes a).length) (hp : Finds p (Game.child x) b c) :
    TrialOK x a (Game.wide F x u) ∧
      (wide p).time (x,u) ≤ 5*(Game.rounds x+1)*budget x a c+15 := by
  obtain ⟨he,ht⟩ := partition_spec h.valid
  have hh := ht.trans (partition_cost x a c h.same
    (h.depth.trans (lg_rounds x)).le h.size h.lower.2 h.small)
  unfold wide Game.wide; scalar_time
  cases hj : Game.partition u with
  | inl s =>
    rw [hj] at he
    obtain ⟨hc,ht⟩ := combine_spec h he hz hp
    exact ⟨hc,by simp only [Sum.elim]; ring_nf at *; omega⟩
  | inr z =>
    rw [hj] at he
    have hc : Separated u.1 z := he
    rw [h.same] at hc
    exact ⟨hc,by simp only [Sum.elim]; ring_nf at *; omega⟩

theorem big_spec (h : Common x a) (hn : (Game.nodes a).length ≤ Game.width x*b)
    (hw : Game.pieces x < (Game.nodes a).length)
    (hz : a.2.2 ≤ (Game.nodes a).length) (hp : Finds p (Game.child x) b c) :
    TrialOK x a (Game.bigTrial F (x,a)) ∧
      (bigTrial p).time (x,a) ≤ trialCost x a c := by
  have hw' := h.big hw hn
  obtain ⟨he,ht⟩ := wide_spec hw' hz hp
  have := broad_time x a
  have := budget_ge x a c
  have := Nat.mul_le_mul_left (Game.rounds x) (budget_ge x a c)
  have hd : groups x < Game.rounds x := hw'.depth.trans (lg_rounds x)
  refine ⟨he,?_⟩
  unfold bigTrial trialCost; scalar_time; ring_nf at *; omega

theorem trial_spec (h : Common x a) (hk : groups x ≤ lg x)
    (hn : (Game.nodes a).length ≤ Game.width x*b)
    (hz : a.2.2 ≤ (Game.nodes a).length) (hp : Finds p (Game.child x) b c) :
    TrialOK x a (Game.trial F (x,a)) ∧
      (trial p).time (x,a) ≤ 2*trialCost x a c := by
  have := pieces_time x
  have := len_le (arg.snd.seq nodes) (x,a)
  have := budget_ge x a c
  have := Nat.mul_le_mul_left (Game.rounds x) (budget_ge x a c)
  have := lg_rounds x
  unfold trial Game.trial
  simp only [time_branch,binary,time_pair,time_seq,time_atom,WM.Machine.Op.steps,decide_eq_true_eq]
  split
  · next hw =>
    obtain ⟨he,ht⟩ := small_spec h hw c
    refine ⟨he,?_⟩
    simp only [nodes,arg,fst,snd,time_atom,WM.Machine.Op.steps,time_seq,trialCost] at *
    ring_nf at *; omega
  · next hw =>
    obtain ⟨he,ht⟩ := big_spec h hn (lt_of_not_ge hw) hz hp
    refine ⟨he,?_⟩
    simp only [nodes,arg,fst,snd,time_atom,WM.Machine.Op.steps,time_seq,trialCost] at *
    ring_nf at *; omega

end P
end
end WM.Route.Game
