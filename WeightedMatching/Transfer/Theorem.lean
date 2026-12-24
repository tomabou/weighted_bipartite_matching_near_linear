import WeightedMatching.Transfer.Turn
namespace WM.Route.Transfer
open Machine Machine.Code Cut
open Game (Finder Finds Active)
noncomputable section

def price (x : Game.Env) (d : Plan) (c : ℕ) :=
  (Game.rounds x+1)*(perRound x d c+3000*(Game.bits x+1))

def result (x : Game.Env) (d : Plan) (E : Edges) (m : Mass) :=
  Meets x d E m (start (x,d)).2 (Game.rounds x)

structure Valid (x : Game.Env) (d : Plan) (E : Edges) (m : Mass) (j k : ℕ) : Prop where
  setup : Setup d E m k
  tuned : Game.Tuned x j
  index : Game.bits x = bits (config d)
  pos : 0 < volume m (vertices d)
  log : 2*volume m (vertices d) < 2^Game.lg x
  size : 2*volume m (vertices d) ≤ Game.capacity x j

variable {x : Game.Env} {d : Plan} {E : Edges} {m : Mass} {k j n c B : ℕ}
  {r : Roll} {s : Trace} {u : List ℕ} {F : Finder} {f : Code ℝ F}

theorem Valid.roll (h : Valid x d E m j k) :
    Roster (vertices d) m (Game.bits x) (Game.lg x) (start (x,d)).2 := by
  have he := (Nat.le_mul_of_pos_left _ (Game.rounds_pos x)).trans h.tuned.space
  rw [h.index] at he ⊢
  exact roster h.setup.nodup h.setup.measure h.pos h.log he h.tuned.log

theorem P.play_spec (g : Setup d E m k) (hn : Game.bits x = bits (config d))
    (hr : Roster (vertices d) m (Game.bits x) (Game.lg x) r)
    (hb : r.2.length ≤ B) (hf : Finds f x B c) :
    Meets x d E m r (Game.rounds x) (Transfer.play F ((x,d),r)) ∧
    (P.play f).time ((x,d),r) ≤
      (Game.rounds x+1)*(perRound x d c*(volume m (vertices d)+1)+200) := by
  obtain ⟨he,ht⟩ := times_spec (Γ := Instance) (arg.fst.fst.seq Game.P.rounds)
    freeStart.inl (P.turn f) ((x,d),r) (Meets x d E m r)
    (perRound x d c*(volume m (vertices d)+1)) (initial _ _ _ _ _)
    (fun _ hi => P.turn_spec g hn hr hb hf hi)
  refine ⟨he,ht.trans ?_⟩
  have := Game.P.rounds_time x
  unfold freeStart Game.P.blank; scalar_time; ring_nf; omega

theorem P.start_time (g : Setup d E m k) (x : Game.Env) :
    start.time (x,d) ≤ 1300*(bits (config d)+1)*(volume m (vertices d)+1) := by
  have hh := copies_time (bits (config d)) d.2.2.1 (points d)
  rw [raw_size g.nodup g.measure] at hh
  have := g.length_le
  have := Nat.mul_le_mul_left (bits (config d)) g.length_le
  change copies.time (bits (config d),d.2.2) ≤ _ at hh; unfold start; scalar_time; unfold config vertices points bits at *; ring_nf at *; omega

theorem top_repair (h : Valid x d E m j k) :
    let t := (P.top (Game.P.strategy j)).run (x,d)
    result x d E m t.val ∧ t.time ≤
      price x d (Game.complexity j x) * (volume m (vertices d)+1) := by
  obtain ⟨he,ht⟩ := P.play_spec h.setup h.index h.roll (h.roll.size.le.trans h.size) (Game.core h.tuned)
  dsimp only; rw [Code.value]
  refine ⟨he,?_⟩
  have hs := P.start_time h.setup x
  rw [← h.index] at hs
  change (P.top _).time _ ≤ _
  rw [P.top,time_seq]
  change (P.play _).time (start (x,d)) ≤ _ at ht
  unfold price; ring_nf at *; omega

theorem Valid.success (h : Valid x d E m j k) (hs : result x d E m (.inl s)) :
    Record d E m (start (x,d)).2 (Game.rounds x) s ∧
    ∀ S ⊆ vertices d, volume m S ≤ volume m (vertices d \ S) →
      2*volume m S ≤ 4*Game.rate x*
        (Game.cost (Game.realized s.2.2) S+volume (freq s.2.1) S) := by
  change Active _ _ _ _ ∧ Record _ _ _ _ _ _ at hs
  refine ⟨hs.2,?_⟩
  intro S hS hl
  have he := hs.1.finished h.tuned.log le_rfl (image (start (x,d)).2 S)
  rw [image_side h.roll hS hl] at he
  exact he.trans (Nat.mul_le_mul_left _ (hs.2.cost S))

theorem Valid.exact (h : Valid x d E m j k) (hs : result x d E m (.inl s))
    (hz : tolerance d = 0) :
    Game.History (start (x,d)).2.2.toFinset (Game.rounds x) (real s.2.2) ∧
    Game.Expansion (start (x,d)).2.2.toFinset (real s.2.2) (4*Game.rate x) := by
  change Active _ _ _ _ ∧ Record _ _ _ _ _ _ at hs
  rw [← hs.2.exact hz]
  exact ⟨hs.1.history,hs.1.finished h.tuned.log le_rfl⟩

theorem Failure.impossible (h : Failure d E m u) {b : ℕ} (hb : b < bound d)
    (he : Expands (vertices d) E m b) : False := by
  have hl := h.1.light
  have hs := h.1.sparse
  have hh := he _ h.1.sub
  rw [min_eq_left (by have := volume_sub m h.1.sub; omega)] at hh
  have hc : 0 < cut E u.toFinset := Nat.pos_of_mul_pos_left (h.1.nonempty.trans_le hh)
  exact (Nat.mul_lt_mul_of_pos_right hb hc).not_ge (hs.trans hh)

end
end WM.Route.Transfer
