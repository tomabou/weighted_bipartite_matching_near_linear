import WeightedMatching.Game.Time
namespace WM.Route.Game
open Machine
noncomputable section

variable {F : Finder} {x : Env} {V : Verts} {i c : ℕ} {s : State} {g l : Links}
  {w : List ℕ} {a : Proposal} {p : Code ℝ F}

/-- A finder need only handle feasible histories, up to one
ordinary round before the fixed response budget. -/
def Finds (p : Code ℝ F) (x : Env) (b c : ℕ) : Prop :=
  ∀ w, Site (bits x) (lg x) w → w.length ≤ b → ∀ i < rounds x, ∀ g,
    History w.toFinset i g →
    Prepared x w.toFinset g (F (x,w,g)) ∧ p.time (x,w,g) ≤ c*w.length

def Ready (x : Env) (w : List ℕ) (i : ℕ) (s : State) :=
  Site (bits x) (lg x) w ∧ Active x w.toFinset i s

def price (x : Env) (c : ℕ) := c+2000*(bits x+1)

theorem Active.prepared (h : Active x V i s) (hk : 2 ≤ lg x)
    (ha : Prepared x V s.1 a) :
    Enabled x V i s (s.2.elim a Sum.inr) := by
  have hm := h.mode
  cases he : s.2 with
  | none =>
    rw [he,Option.elim_none] at hm
    exact ha.enable hm hk s rfl
  | some p =>
    rw [he,Option.elim_some] at hm
    exact hm

theorem Enabled.length (h : Enabled x V i s a) :
    a.elim List.length (fun z => (force z).length) ≤ V.card := by
  cases a with
  | inl u =>
    change Account _ _ _ _ ∧ Ordinary _ _ u at h
    exact (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)).trans h.2.valid.half
  | inr p =>
    change Finishing _ _ _ _ p at h
    exact (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)).trans h.stage.force_ok.2.2

theorem Enabled.size (h : Enabled x V i s a) (n : ℕ) (w : List ℕ) :
    ((present n w a).2.elim 0 fun v => v.2.1.length) ≤ V.card := by
  cases a with
  | inl => exact Nat.zero_le _
  | inr p =>
    change Finishing _ _ _ _ p at h
    have := h.stage.space
    change p.2.1.length ≤ _
    omega

structure Action (x : Env) (w : List ℕ) (i : ℕ) (s : State) (a : Message) : Prop where
  legal : Legal x w.toFinset i s a
  size : (a.2.elim 0 fun v => v.2.1.length) ≤ w.length

theorem Finds.ask {b : ℕ} (h : Finds p x b c) (hr : Ready x w i s) (hb : w.length ≤ b)
    (hi : i < rounds x) :
    Action x w i s (request F (x,w,s)) ∧
      (P.request p).time (x,w,s) ≤ price x c*w.length := by
  obtain ⟨hf,ht⟩ := h w hr.1 hb i hi s.1 hr.2.history
  have he := hr.2.prepared hr.1.log hf
  have hm := he.length.trans hr.1.card.le
  refine ⟨⟨valid_request hr.1 hr.2 hf,(he.size _ _).trans hr.1.card.le⟩,
    (P.request_time p x w s hm).trans ?_⟩
  have hl := hr.1.pos
  have := Nat.le_mul_of_pos_right (bits x) (show 0 < w.length by omega)
  unfold price; ring_nf at *; omega

theorem Action.tell {a : Message} (h : Action x w i s a) (hr : Ready x w i s)
    (hl : Response a.1 l) :
    Ready x w (i+1) (respond ((x,s),a,l)) ∧
      P.respond.time ((x,s),a,l) ≤ 1000*(bits x+1)*w.length := by
  refine ⟨⟨hr.1,h.legal.2 _ hl⟩,(P.respond_time _ _ _ _).trans ?_⟩
  have hm := (hl.cover h.legal.1).length
  rw [hr.1.card] at hm
  have ht := hr.1.pos
  have := Nat.mul_le_mul_left (382*bits x+249) h.size
  have := Nat.mul_le_mul_left (151*bits x+216) (show l.length ≤ w.length by omega)
  ring_nf at *; omega

end
end WM.Route.Game
