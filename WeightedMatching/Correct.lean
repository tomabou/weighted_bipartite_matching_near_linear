import WeightedMatching.Exchange
import WeightedMatching.Rows

/-! One search, the two nested loops, and total correctness for arbitrary scores. -/
namespace WM.Algo
open Machine

variable {W : Type} [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
variable {E M : Edges W} {c : Edge W → W} {p : Prices W} {F : Forest W}
variable {s : Stage W}

def Ready (E : Edges W) (c : Edge W → W) (s : Stage W) : Prop :=
  ∃ p F, Dual E c s.2 p ∧ s.1 = board E c p F

def Outcome (E : Edges W) (c : Edge W → W) (M : Edges W) (r : Result W) : Prop :=
  match r with
  | .inl t => Ready E c t ∧ t.2.length = M.length + 1
  | .inr N => ∃ p, Dual E c N p ∧ p.mu = 0

def StepSpec (E : Edges W) (c : Edge W → W) (M : Edges W) (old : Forest W)
    (r : Sum (Phase W) (Result W)) : Prop :=
  match r with
  | .inl t => ∃ p F, SearchInv E c M p F ∧ t = board E c p F ∧ F.seen.card = old.seen.card + 1
  | .inr b => Outcome E c M b

theorem halt (h : SearchInv E c M p F)
    (hmin : ∀ e ∈ E, F.boundary e → p.mu ≤ p.slack c e) :
    ∃ q, Dual E c M q ∧ q.mu = 0 :=
  ⟨_, (h.shift h.dual.nonneg le_rfl hmin).dual, sub_self _⟩

theorem takeRow_spec (h : SearchInv E c M p F)
    {e : Edge W} (he : e ∈ E) (hb : F.boundary e)
    (hm : ∀ f ∈ E, F.boundary f → p.slack c e ≤ p.slack c f) :
    StepSpec E c M F (takeRow M (board E c p F) (row p c F e)) := by
  unfold takeRow
  simp only [decide_eq_true_eq]
  split
  · rename_i hle
    exact halt h (fun f hf hc => le_trans hle (hm f hf hc))
  · rename_i hgt
    have hd : p.slack c e ≤ p.mu := le_of_not_ge hgt
    have hs := h.shift (h.dual.feasible e he) hd hm
    have ht : (p.shift F (p.slack c e)).slack c e = 0 := by
      rw [Prices.shift_boundary hb, sub_self]
    have hp : ∃ P, F.alt (src e) = some P := Option.isSome_iff_exists.mp hb.1
    obtain ⟨P, hp⟩ := hp
    simp only [path, slack, row, hp, Option.getD_some, shift_board]
    have hmate := mate_spec M (dst e)
    cases hh : mate M (dst e) with
    | none =>
      rw [hh] at hmate
      obtain ⟨hd',hl⟩ := hs.augment he ht hp hmate
      exact ⟨⟨_, F, hd', rfl⟩, hl⟩
    | some m =>
      rw [hh] at hmate
      obtain ⟨hme,hmd⟩ := hmate
      have hg := hs.grow he ht hb hp hme hmd
      have hne : dst m ∉ F.seen := hmd.symm ▸ hb.2
      refine ⟨_,_,hg,extend_board _ _,?_⟩
      exact Finset.card_insert_of_notMem hne

theorem step_spec (h : SearchInv E c M p F) :
    StepSpec E c M F (step M (board E c p F)) := by
  unfold step
  have hmin := closest_min (board E c p F).2
  cases hc : closest (board E c p F).2 with
  | none =>
    rw [hc] at hmin
    exact halt h (fun e he hb => False.elim (hmin _ (List.mem_map_of_mem he)
      (eligible_row.mpr hb)))
  | some r =>
    rw [hc] at hmin
    obtain ⟨hr,hel,hbest⟩ := hmin
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact takeRow_spec h he (eligible_row.mp hel)
      (fun f hf hb => hbest _ (List.mem_map_of_mem hf) (eligible_row.mpr hb))

theorem search_terminates (h : SearchInv E c M p F) {k : ℕ}
    (hk : M.length < F.seen.card + k) :
    ∃ r, iterate (step M) k (board E c p F) = .inr r ∧ Outcome E c M r := by
  induction k generalizing p F with
  | zero => have := h.card; omega
  | succ k ih =>
    rw [iterate]
    have hs := step_spec h
    cases hstep : step M (board E c p F) with
    | inl t =>
      rw [hstep] at hs
      obtain ⟨p',F',h',rfl,hn⟩ := hs
      exact ih h' (by omega)
    | inr r =>
      rw [hstep] at hs
      exact ⟨r,rfl,hs⟩

theorem round_spec (h : Ready E c s) {k : ℕ} (hk : s.2.length < k) :
    Outcome E c s.2 (round k s) := by
  obtain ⟨p,F,hd,he⟩ := h
  obtain ⟨r,hr,hout⟩ := search_terminates (SearchInv.start hd) (k := k) (by omega)
  unfold round
  rw [he, reset_board, hr]
  exact hout

variable {G : Instance W}

omit [IsOrderedAddMonoid W] in
theorem Ready.matching (h : Ready E c s) : Matching E s.2 := by
  obtain ⟨_,_,hd,_⟩ := h
  exact hd.matching

theorem rounds_terminate (h : Ready G.edges c s) {k : ℕ}
    (hk : G.cap < s.2.length + k) :
    ∃ M, iterate (round (G.cap + 1)) k s = .inr M ∧ (∃ p, Dual G.edges c M p ∧ p.mu = 0) := by
  induction k generalizing s with
  | zero => have := h.matching.length_le_cap; omega
  | succ k ih =>
    rw [iterate]
    have hr := round_spec h (Nat.lt_succ_of_le h.matching.length_le_cap)
    cases he : round (G.cap + 1) s with
    | inl t =>
      rw [he] at hr
      obtain ⟨ht,hl⟩ := hr
      exact ih ht (by omega)
    | inr M =>
      rw [he] at hr
      exact ⟨M,rfl,hr⟩

theorem seed_ready (E : Edges W) (c : Edge W → W) :
    Ready E c (seed E c (highest E c)) := by
  obtain ⟨hn,hub⟩ := highest_upper E c
  refine ⟨_,⟨fun _ => none, ∅⟩, Dual.initial E c _ hn hub, ?_⟩
  simp [seed, board, row, Prices.slack]

theorem maximize_dual (G : Instance W) (c : Edge W → W) :
    ∃ p, Dual G.edges c (maximize G c) p ∧ p.mu = 0 := by
  obtain ⟨M,hr,hbest⟩ := rounds_terminate (G := G) (seed_ready G.edges c)
    (k := G.cap + 1) (by omega)
  unfold maximize finish
  rw [hr]
  exact hbest

end WM.Algo
