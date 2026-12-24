import WeightedMatching.Wire.Write

/-! A nonnegative maximum identifies an actual eligible leaf. This holds
for arbitrary link signs and arbitrary nonzero real magnitudes. -/
namespace WM.Wire
open Machine Trie

variable {W : Type} [Field W] [LinearOrder W] [IsStrictOrderedRing W]
variable {n h : ℕ} {l : Layer W} {u : Bank W h} {R : Values W} {i j : ℕ} {a : Link W}

def Ready (n : ℕ) (u : Bank W h) (R : Values W) (b : ℕ) :=
  ∃ i < 2^n, ∃ s, R i = some (b,s) ∧ 0 ≤ s + (atNode n u i).2

def Spike (u : Bank W h) (b : ℕ) := ∃ s, winner u = some (b,s) ∧ 0 ≤ s

theorem transfer (ha : Ok n a) (t : Tag W) (x : W) :
    0 ≤ (x+a.2.2.2)/|a.2.1| + t.2 ↔ 0 ≤ x + (absorb a t).2 := by
  have hp := abs_pos.mpr ha.2
  rw [← neg_le_iff_add_nonneg,le_div_iff₀ hp]
  simp only [absorb]
  constructor <;> intro hh <;> linarith only [hh]

theorem reduce_ready (hl : LayerRep n l R) {b : ℕ}
    (hr : Ready n u (values n l) b) :
    Ready n (h := h+1) (l,u) R b := by
  obtain ⟨j,hj,s,hs,hc⟩ := hr
  obtain ⟨i,hi,he⟩ := (hl.built _ hj).mem
    (fun _ _ => select_mem _ _ cmp) hs
  rw [hl.entry _ hj _ hi] at he
  split at he
  · rename_i howner
    cases heq : R i with
    | none => simp [heq,convert] at he
    | some p =>
      obtain ⟨k,x⟩ := p
      simp only [heq,convert,Option.map_some,Option.some.injEq,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      refine ⟨i,hi,x,heq,?_⟩
      rw [atNode, howner, ← transfer (hl.ok i hi)]
      exact hc
  · contradiction

theorem raise_ready (hl : LayerRep n l R) (hr : ∃ b, Ready n (h := h+1) (l,u) R b) :
    ∃ b, Ready n u (values n l) b := by
  obtain ⟨b,i,hi,s,he,hc⟩ := hr
  have ho := hl.ok _ hi
  have ht := hl.entry _ ho.1 i hi
  rw [if_pos rfl,he] at ht
  simp only [convert,Option.map_some] at ht
  obtain ⟨⟨k,x⟩,hx,hx'⟩ := (hl.built _ ho.1).optimal (score := Prod.snd)
    (fun _ _ => by simp [cmp]) ht
  refine ⟨k,_,ho.1,x,hx,?_⟩
  rw [atNode,← transfer ho] at hc
  exact hc.trans (add_le_add_right hx' _)

theorem Rep.recover (hu : Rep n u R) {b : ℕ} (hs : Spike u b) : Ready n u R b := by
  induction h generalizing R with
  | zero =>
    obtain ⟨s,he,hp⟩ := hs
    rw [Rep] at hu
    obtain ⟨i,hi,hi'⟩ := hu.1.mem (fun _ _ => select_mem _ _ cmp) he
    exact ⟨i,hi,s,(hu.2 i hi).symm.trans hi',by simpa only [atNode,add_zero] using hp⟩
  | succ h ih =>
    change Layer W × Bank W h at u
    obtain ⟨l,u⟩ := u
    rw [Rep] at hu
    exact reduce_ready hu.1 (ih hu.2 hs)

theorem Rep.detect (hu : Rep n u R) (hr : ∃ b, Ready n u R b) : ∃ b, Spike u b := by
  induction h generalizing R with
  | zero =>
    obtain ⟨b,i,hi,s,he,hp⟩ := hr
    rw [Rep] at hu
    obtain ⟨⟨k,x⟩,hx,hx'⟩ := hu.1.optimal (score := Prod.snd) (fun _ _ => by simp [cmp])
      ((hu.2 i hi).trans he)
    simp only [atNode,add_zero] at hp
    exact ⟨k,x,hx,hp.trans hx'⟩
  | succ h ih =>
    change Layer W × Bank W h at u
    obtain ⟨l,u⟩ := u
    rw [Rep] at hu
    exact ih hu.2 (raise_ready hu.1 hr)

def peek (u : Bank W h) : Option ℕ :=
  (winner u).bind fun x => if 0 ≤ x.2 then some x.1 else none

omit [IsStrictOrderedRing W] in
theorem peek_iff (u : Bank W h) (b : ℕ) : peek u = some b ↔ Spike u b := by
  unfold peek Spike
  cases winner u with
  | none => simp
  | some x =>
    obtain ⟨i,s⟩ := x
    by_cases hp : 0 ≤ s <;> simp [hp]

theorem Rep.exact (hu : Rep n u R) :
    (∀ b, peek u = some b → Ready n u R b) ∧
      (peek u = none ↔ ∀ b, ¬Ready n u R b) := by
  have hf : ∀ b, peek u = some b → Ready n u R b :=
    fun b hs => hu.recover ((peek_iff _ b).mp hs)
  refine ⟨hf,fun hz b hb => ?_,fun hn => ?_⟩
  · obtain ⟨c,hc⟩ := hu.detect ⟨b,hb⟩
    have he := (peek_iff _ _).mpr hc
    rw [hz] at he
    contradiction
  · cases he : peek u with
    | none => rfl
    | some b => exact (hn b (hf b he)).elim

end WM.Wire
