import WeightedMatching.Tally.Basic
namespace WM.Route.Tally
open Trie Cut Finset

def index (a : Bag) := ((summary a.2).getD (0,0)).1
def dec (n : ℕ) (a : Bag) := change n a (index a) (val n a (index a)-1)
def step (n : ℕ) (s : Bag × Source) := (dec n s.1,(index s.1,0)::s.2)
def list (n : ℕ) (a : Bag) : Source := ((step n)^[a.1] (a,[])).2
def keys (n : ℕ) (a : Bag) := unique n id ((list n a).map Prod.fst)

variable {n i j : ℕ} {V U : Verts} {a : Bag} {m : Mass} {l : Source}

theorem first_present {A : Type} {t : T A} (h : Built first n t)
    (he : summary t = none) (i : ℕ) : get n t i = none := by
  induction n generalizing i t with
  | zero => exact he
  | succ n ih =>
    rw [Built] at h
    rw [h.1,first] at he
    have hs : summary (Trie.left t) = none ∧ summary (right t) = none := by
      cases hw : summary (Trie.left t) <;> simp [hw] at he ⊢; assumption
    rw [Trie.get]; split
    · exact ih h.2.1 hs.1 _
    · exact ih h.2.2 hs.2 _

theorem Valid.index (h : Valid n a) (hp : 0 < a.1) :
    Tally.index a < 2^n ∧ 0 < val n a (Tally.index a) := by
  cases he : summary a.2 with
  | none =>
    have hh := first_present h.built he
    have hz : a.1 = 0 := by rw [h.total]; simp [volume,val,lookup,hh]
    omega
  | some p =>
    have hf : ∀ x y : Option (ℕ × ℕ), first (x,y) = x ∨ first (x,y) = y := by
      intro x y; cases x <;> simp [first]
    obtain ⟨i,hi,ht⟩ := h.built.mem hf he
    rw [h.data _ hi,entry] at ht
    simp only [decide_eq_true_eq] at ht
    split at ht
    · contradiction
    · next hu =>
      have := Option.some.inj ht
      simp only [Tally.index,he,← this,Option.getD_some]
      exact ⟨hi,Nat.pos_of_ne_zero hu⟩

theorem Valid.dec (h : Valid n a) (hp : 0 < a.1) :
    Valid n (Tally.dec n a) ∧ (Tally.dec n a).1+1 = a.1 ∧
    ∀ i < 2^n, val n (Tally.dec n a) i + (if Tally.index a = i then 1 else 0) = val n a i := by
  obtain ⟨hi,ht⟩ := h.index hp
  have := h.le hi
  refine ⟨h.set hi _,?_,?_⟩
  · simp only [Tally.dec,change]; omega
  · intro j hj
    by_cases hh : Tally.index a = j
    · subst j; rw [Tally.dec,val_change,if_pos rfl]; omega
    · rw [Tally.dec,val_ne hi hj (Ne.symm hh),if_neg hh,add_zero]

theorem Valid.enumerate (h : Valid n a) :
    (list n a).length = a.1 ∧ Bounded n Prod.fst (list n a) ∧
    ∀ i < 2^n, freq (list n a) i = val n a i := by
  suffices ∀ j a, Valid n a → a.1 = j → ∀ p : Source,
      let l := ((step n)^[j] (a,p)).2
      l.length = p.length+j ∧ (∀ t ∈ l, t ∈ p ∨ t.1 < 2^n) ∧
        ∀ i < 2^n, freq l i = freq p i + val n a i by
    simpa only [list,Bounded,List.length_nil,zero_add,List.not_mem_nil,false_or,
      show freq [] = fun _ => 0 from rfl] using this a.1 a h rfl []
  intro j
  induction j with
  | zero =>
    intro a ha he p
    refine ⟨rfl,fun _ ht => Or.inl ht,fun i hi => ?_⟩
    have := ha.le hi
    simp only [Function.iterate_zero_apply]; omega
  | succ j ih =>
    intro a ha he p
    have hp : 0 < a.1 := by omega
    obtain ⟨hv,hl,hc⟩ := ha.dec hp
    rw [Function.iterate_succ_apply]
    obtain ⟨h₁,h₂,h₃⟩ := ih _ hv (by omega) ((Tally.index a,0)::p)
    rw [List.length_cons] at h₁
    refine ⟨h₁.trans (by omega),?_,?_⟩
    · intro t ht
      rcases h₂ _ ht with hh|hh
      · rcases List.mem_cons.mp hh with rfl|hh
        · exact Or.inr (ha.index hp).1
        · exact Or.inl hh
      · exact Or.inr hh
    · intro i hi
      specialize h₃ i hi
      rw [freq_cons] at h₃
      change freq ((step n)^[j] (Tally.dec n a,(Tally.index a,0)::p)).2 i = _
      have := hc i hi
      dsimp only at h₃; omega

theorem Rep.enumerate (h : Rep n a V m) :
    (list n a).length = volume m V ∧ Within V (list n a) ∧
      ∀ v ∈ V, freq (list n a) v = m v := by
  obtain ⟨hl,hb,hf⟩ := h.toValid.enumerate
  refine ⟨hl.trans h.size,?_,fun v hv => (hf _ (h.fit v hv)).trans (h.get hv)⟩
  intro p hp
  by_contra hv
  have hh := (hf _ (hb _ hp)).trans (h.absent (hb _ hp) hv)
  have ht : p ∈ segment Prod.fst (list n a) p.1 := List.mem_filter.mpr ⟨hp,decide_eq_true rfl⟩
  exact (List.length_pos_of_mem ht).ne' hh

theorem Rep.keys (h : Rep n a V m) (hm : ∀ v ∈ V, 0 < m v) :
    (Tally.keys n a).Nodup ∧ (Tally.keys n a).toFinset = V := by
  obtain ⟨_,hi,he⟩ := h.enumerate
  have hb : Bounded n id ((list n a).map Prod.fst) := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact h.fit _ (hi _ hp)
  refine ⟨Trie.nodup hb,?_⟩
  ext v
  rw [Tally.keys,List.mem_toFinset,mem_unique hb (fun _ _ _ _ h => h)]
  constructor
  · intro hv; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv; exact hi _ hp
  · intro hv; apply List.count_pos_iff.mp
    rw [Greedy.count_map,he _ hv]; exact hm v hv

end WM.Route.Tally
