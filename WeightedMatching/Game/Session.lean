import WeightedMatching.Game.FrameCode

namespace WM.Route.Game
open Greedy (Requests)
abbrev Receipt := Frames × List ℕ
abbrev Session := Receipt ⊕ List ℕ
abbrev Room := Env × Arena
abbrev Meeting := Room × Blocks

def distribute (x : Env) (w : List ℕ) (qs : Queries) (r : Requests) : Receipt :=
  (process x qs r,Greedy.all r ++ w)

def turn (y : Room) (w : List ℕ) (qs : Queries) : Session :=
  (exchange y.2 (tasks qs)).elim (fun r => .inl (distribute y.1 w qs r)) Sum.inr

def tick (F : Finder) (y : Room) (s : Session) : Session :=
  s.elim (fun f => turn y f.2 (collect F y.1 f.1)) Sum.inr

def meet (F : Finder) (m : Meeting) : Session :=
  (tick F m.1)^[rounds m.1.1] (.inl (seed m.2,[]))

def Ongoing (m : Meeting) (b i : ℕ) (s : Session) :=
  s.elim (fun t => Batch m.1.2 m.1.1 b i m.2 t.1 t.2) (Separated m.1.2)

def perTick (m : Meeting) (c : ℕ) :=
  fee m.1.2 m.2.length + (c+6000*(bits m.1.1+1))*(m.2.flatten.length+m.2.length+1)

def meetCost (m : Meeting) (c : ℕ) :=
  (rounds m.1.1+1)*(perTick m c+1000)

namespace P
open Machine Machine.Code
noncomputable section
variable {F : Finder} {p : Code ℝ F} {x : Env} {a : Arena} {b i c : ℕ}
  {w : List ℕ} {fs : Frames} {qs : Queries} {rs : Requests} {ws : Blocks}

def rounds : Code ℝ Game.rounds := ((nat 21).binary arg.fst.snd .mulI).binary (atom .oneI) .plusI

def distribute : Code ℝ (fun u : (Env × List ℕ) × Queries × Requests =>
    Game.distribute u.1.1 u.1.2 u.2.1 u.2.2) :=
  ((arg.fst.fst.pair arg.snd).seq process).pair ((arg.snd.snd.seq leftover).append arg.fst.snd)

def turn : Code ℝ (fun u : (Room × List ℕ) × Queries => Game.turn u.1.1 u.1.2 u.2) :=
  caseSum ((arg.fst.fst.snd.pair (arg.snd.seq tasks)).seq exchange)
    ((((arg.fst.fst.fst.fst.pair arg.fst.fst.snd).pair (arg.fst.snd.pair arg.snd)).seq distribute).inl)
    arg.snd.inr

def tick (p : Code ℝ F) : Code ℝ (fun u : Room × Session => Game.tick F u.1 u.2) :=
  caseSum arg.snd
    (((arg.fst.fst.pair arg.snd.snd).pair
      ((arg.fst.fst.fst.pair arg.snd.fst).seq (collect p))).seq turn)
    arg.snd.inr

def meet (p : Code ℝ F) : Code ℝ (Game.meet F) :=
  times (arg.fst.fst.seq rounds) (((arg.snd.seq seed).pair (atom .nil)).inl)
    ((arg.fst.fst.pair arg.snd).seq (tick p))

theorem rounds_time (x : Env) : rounds.time x ≤ 100 := by
  unfold rounds; simp only [arg,binary,fst,snd,time_seq,time_pair,time_atom,WM.Machine.Op.steps,nat_time]; decide

theorem distribute_time (hb : Batch a x b i ws (qs.map Prod.fst) w)
    (hq : ∀ q ∈ qs, Asked x b a.2.2 i q)
    (hg : Grouped (verts a) ws) (hr : Filled a (Game.tasks qs) rs) :
    distribute.time ((x,w),qs,rs) ≤ 500*qs.length+100+
      (1000*(bits x+1)+400)*ws.flatten.length := by
  have ht := List.forall₂_map_left_iff.mp hr.served.2.1
  have hf := (fair hq hb.same hg).1
  have hl : (Greedy.all rs).length ≤ ws.flatten.length := by
    have hs := (fair hq hb.same hg).2
    rw [← List.toFinset_card_of_nodup hg.1,← hs,← List.toFinset_card_of_nodup hr.served.1.disjoint]
    exact Finset.card_le_card (fun _ hv =>
      List.mem_toFinset.mpr (hr.remaining.2 (List.mem_toFinset.mp hv)))
  have := process_time hq ht hr.few
  rw [hb.same] at this
  have hh := leftover_time rs
  rw [← ht.length_eq] at hh
  rw [distribute,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (append_le _ _ _) _) _)
  scalar_time; ring_nf at *; omega

theorem turn_spec (g : FieldOK a) (hg : Grouped (verts a) ws)
    (hb : Batch a x b i ws (qs.map Prod.fst) w)
    (hq : ∀ q ∈ qs, Asked x b a.2.2 i q) :
    Ongoing ((x,a),ws) b (i+1) (Game.turn (x,a) w qs) ∧
    turn.time (((x,a),w),qs) ≤ fee a ws.length + 600*ws.length + 200 +
      (1000*(bits x+1)+400)*ws.flatten.length := by
  obtain ⟨he,ht⟩ := exchange_spec g (fair hq hb.same hg).1
  have hh : qs.length = ws.length := by rw [← hb.same,blocks,List.length_map,List.length_map]
  rw [show (Game.tasks qs).length = ws.length by rw [Game.tasks,List.length_map,hh]] at ht
  have hk := tasks_time qs
  rw [hh] at hk
  unfold turn Game.turn; scalar_time
  cases hj : Game.exchange a (Game.tasks qs) with
  | inl r =>
    rw [hj] at he
    change Filled _ _ _ at he
    have hd := distribute_time hb hq hg he
    rw [hh] at hd
    exact ⟨batch_process hb hq hg he,by simp only [Sum.elim]; omega⟩
  | inr u =>
    rw [hj] at he
    exact ⟨he,by simp only [Sum.elim]; omega⟩

theorem tick_spec (g : FieldOK a) (hg : Grouped (verts a) ws) (hp : Finds p x b c)
    (hi : i < Game.rounds x) (s : Session) (h : Ongoing ((x,a),ws) b i s) :
    Ongoing ((x,a),ws) b (i+1) (Game.tick F (x,a) s) ∧
      (tick p).time ((x,a),s) ≤ perTick ((x,a),ws) c := by
  cases s with
  | inl t =>
    change Batch a x b i ws t.1 t.2 at h
    obtain ⟨hq,ht⟩ := collect_spec hp hi h.ready
    have hs : (Game.collect F x t.1).map Prod.fst = t.1 := by
      simp [Game.collect,Function.comp_def]
    have hb : Batch a x b i ws ((Game.collect F x t.1).map Prod.fst) t.2 := by rw [hs]; exact h
    obtain ⟨ha,he⟩ := turn_spec g hg hb hq
    have hl : t.1.length = ws.length := by rw [← h.same,blocks,List.length_map]
    rw [h.same,hl] at ht
    refine ⟨ha,?_⟩
    unfold tick perTick; scalar_time; simp only [Sum.elim]
    unfold price at ht; ring_nf at *; omega
  | inr u =>
    refine ⟨h,?_⟩
    unfold tick perTick; scalar_time; simp only [Sum.elim]; ring_nf; omega

theorem meet_spec (g : FieldOK a) (hg : Grouped (verts a) ws) (hp : Finds p x b c)
    (h : PartnersOK x b ws) :
    Ongoing ((x,a),ws) b (Game.rounds x) (Game.meet F ((x,a),ws)) ∧
      (meet p).time ((x,a),ws) ≤ meetCost ((x,a),ws) c := by
  unfold meet Game.meet
  have hh := times_spec (W := ℝ) (Γ := Meeting) (arg.fst.fst.seq rounds)
    (((arg.snd.seq seed).pair (atom .nil)).inl)
    ((arg.fst.fst.pair arg.snd).seq (tick p)) ((x,a),ws) (Ongoing ((x,a),ws) b)
    (perTick ((x,a),ws) c+15) (start a h)
    (by
      intro i hi s hs
      obtain ⟨ha,ht⟩ := tick_spec g hg hp hi s hs
      exact ⟨ha,by scalar_time; omega⟩)
  have := seed_time ws
  have := rounds_time x
  refine ⟨hh.1,hh.2.trans ?_⟩
  scalar_time
  unfold meetCost perTick
  dsimp only; ring_nf; omega

end
end P
end WM.Route.Game
