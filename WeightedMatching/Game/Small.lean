import WeightedMatching.Game.Trial

namespace WM.Route.Game
open Machine Machine.Code
noncomputable section
def budget (x : Env) (a : Arena) (c : ℕ) :=
  fee a (pieces x) + (c+10000*(bits x+1))*((nodes a).length+1)
def trialCost (x : Env) (a : Arena) (c : ℕ) :=
  6*(rounds x+1)*budget x a c

variable {x : Env} {a : Arena} {c : ℕ} {p : ℕ × ℕ}
  {u : Task} {t : Slice}

theorem pieces_pos (x : Env) : 0 < pieces x := by unfold pieces width; positivity
theorem budget_ge (x : Env) (a : Arena) (c : ℕ) :
    fee a (pieces x)+10000*((nodes a).length+1) ≤ budget x a c := by
  unfold budget; ring_nf; omega

theorem partition_cost (x : Env) (a : Arena) (c : ℕ) (h : u.1 = a)
    (hi : u.2.1 ≤ rounds x) (hl : u.2.2.length ≤ (nodes a).length)
    (he : 2^u.2.1 ≤ u.2.2.length) (hw : 2^u.2.1 ≤ pieces x) :
    sliceCost u ≤ (rounds x+1)*budget x a c := by
  have := fee_mono a hw
  have := budget_ge x a c
  unfold sliceCost sliceRate
  rw [h]
  exact Nat.mul_le_mul (by omega) (by omega)

namespace P
def nodes : Code ℝ Game.nodes := arg.fst.snd.fst
def short : Code ℝ (fun y : Arena × ℕ × ℕ => Game.short y.1 y.2) :=
  arg.fst.pair (arg.snd.fst.pair
    (((arg.snd.snd.pair (arg.fst.seq nodes)).seq splitAt).fst))

def attach : Code ℝ (fun y : (Arena × ℕ) × Slice => Game.attach y.1.1 y.1.2 y.2) :=
  let pair := ((arg.fst.snd.pair (arg.fst.fst.seq nodes)).seq lastPair).binary (atom .nil) .cons
  caseSum ((arg.fst.fst.pair pair).seq exchange)
    (((arg.fst.fst.fst.seq nodes).pair ((arg.snd.seq leftover).append arg.fst.snd.snd)).inl)
    arg.snd.inr
def little : Code ℝ (fun y : Arena × ℕ × ℕ => Game.little y.1 y.2) :=
  caseSum (short.seq partition)
    (((arg.fst.fst.pair arg.fst.snd.snd).pair arg.snd).seq attach) arg.snd.inr
def smallTrial : Code ℝ Game.smallTrial :=
  (arg.pair (nodes.len.seq peak)).seq little

theorem short_time (a : Arena) (p : ℕ × ℕ) :
    short.time (a,p) ≤ 100*(Game.nodes a).length+75 := by
  have := splitAt_time (W := ℝ) p.2 (Game.nodes a)
  unfold short nodes; scalar_time; omega

theorem attach_spec (h : Common x a) (hp : p.1 < lg x)
    (hl : (Game.nodes a).length ≤ 2*p.2)
    (hs : Sliced (Game.short a p) 1 p.1 t) :
    TrialOK x a (Game.attach a p.2 t) ∧
    attach.time ((a,p.2),t) ≤ fee a (pieces x)+400*(Game.nodes a).length+300 := by
  have hg := last_fair h.nodup hl
  obtain ⟨hh,ht⟩ := exchange_spec h.ok hg
  have hf := fee_mono a (show 1 ≤ pieces x from pieces_pos _)
  have hp' := lastPair_time p.2 (Game.nodes a)
  have hA := fun r : Greedy.Requests => append_le (W := ℝ) (arg.snd.seq leftover)
    arg.fst.snd.snd (((a,p.2),t),r)
  simp only [List.length_cons,List.length_nil,Nat.zero_add] at ht
  unfold attach nodes Game.attach
  scalar_time
  cases he : Game.exchange a [Game.lastPair (Game.nodes a) p.2] with
  | inl r =>
    rw [he] at hh
    change Filled _ _ _ at hh
    refine ⟨finish_short h hp hl hs hh,?_⟩
    have hn := hg.length
    rw [List.toFinset_card_of_nodup h.nodup] at hn
    have hu : (Greedy.all r).length ≤ (Game.nodes a).length := by
      refine le_trans ?_ hn
      rw [← List.toFinset_card_of_nodup hg.nodup,← List.toFinset_card_of_nodup hh.served.1.disjoint]
      exact Finset.card_le_card fun _ hv =>
        List.mem_toFinset.mpr (hh.remaining.2 (List.mem_toFinset.mp hv))
    have hd := hh.served.2.1.length_eq
    simp only [List.length_cons,List.length_nil] at hd
    specialize hA r
    simp only [arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps] at hA
    have := leftover_time r
    simp only [Sum.elim]; omega
  | inr u =>
    rw [he] at hh
    exact ⟨hh,by simp only [Sum.elim]; omega⟩

theorem little_spec (h : Common x a) (hw : (Game.nodes a).length ≤ pieces x)
    (hs : Suitable (Game.short a p) 1) (hi : p.1 < lg x)
    (hl : (Game.nodes a).length ≤ 2*p.2) (c : ℕ) :
    TrialOK x a (Game.little a p) ∧
    little.time (a,p) ≤ (Game.rounds x+3)*budget x a c := by
  obtain ⟨he,ht⟩ := partition_spec hs
  have hn : (Game.short a p).2.2.length ≤ (Game.nodes a).length := List.length_take_le' _ _
  have hv : 2^(Game.short a p).2.1 ≤ (Game.short a p).2.2.length := by rw [hs.len,mul_one]
  have := partition_cost x a c rfl (hi.trans (lg_rounds x)).le hn hv (hv.trans (hn.trans hw))
  have := budget_ge x a c
  have := short_time a p
  unfold little Game.little
  scalar_time
  cases hj : Game.partition (Game.short a p) with
  | inl t =>
    rw [hj] at he
    obtain ⟨hh,hc⟩ := attach_spec h hi hl he
    exact ⟨hh,by simp only [Sum.elim]; ring_nf at *; omega⟩
  | inr u =>
    rw [hj] at he
    exact ⟨he,by simp only [Sum.elim]; ring_nf at *; omega⟩

theorem small_spec (h : Common x a) (hw : (Game.nodes a).length ≤ pieces x) (c : ℕ) :
    TrialOK x a (Game.smallTrial a) ∧
    smallTrial.time a ≤ trialCost x a c := by
  obtain ⟨hs,hi,hl,_⟩ := h.small
  obtain ⟨he,ht⟩ := little_spec h hw hs hi hl c
  have hp := peak_time (Game.nodes a).length
  have hn := len_le nodes a
  have := budget_ge x a c
  refine ⟨he,?_⟩
  unfold smallTrial trialCost; scalar_time; simp only [nodes,arg,fst,snd,time_atom,WM.Machine.Op.steps,time_seq] at hn ⊢
  ring_nf at *; omega

end P
end
end WM.Route.Game
