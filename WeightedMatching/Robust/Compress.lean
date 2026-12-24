import WeightedMatching.Trie.Table
import WeightedMatching.Robust.Chain
import WeightedMatching.Sorting.Sort

/-! Adjacent price gaps larger than θ are shortened to θ. A streaming
pass builds the compressed table without changing any residual whose
absolute value is below the protected range. -/
namespace WM.Robust.Compress
open Scale Lift Expansion Trie
noncomputable section

abbrev Entry := ℕ × ℝ
abbrev State := Option ℝ × ℝ × T ℝ
def start : State := (none,0,.empty)
def change (θ : ℝ) (s : State) (a : Entry) := s.2.1 + s.1.elim 0 (fun r => min θ (a.2-r))
def update (n : ℕ) (θ : ℝ) (s : State) (a : Entry) : State :=
  let z := change θ s a
  (some a.2,z,put n s.2.2 (a.1,z))

def span (θ x y : ℝ) := min θ x ≤ y ∧ y ≤ x

variable {θ x y u v : ℝ} {l : List Entry} {s : State} {a b : Entry} {n : ℕ}

theorem span.add (h : span θ x y) (k : span θ u v) (hp : 0 ≤ θ)
    (hx : 0 ≤ x) (hu : 0 ≤ u) : span θ (x+u) (y+v) := by
  refine ⟨?_,add_le_add h.2 k.2⟩
  apply le_trans _ (add_le_add h.1 k.1)
  rcases le_total θ x with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min hp hu))
  rw [min_eq_right h]
  rcases le_total θ u with h|h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (le_add_of_nonneg_left hx)
  rw [min_eq_right h]; exact min_le_right _ _

theorem span.zero (hp : 0 ≤ θ) : span θ 0 0 := by simp [span,hp]

def Good (n : ℕ) (θ : ℝ) (l : List Entry) (s : State) :=
  (∀ a ∈ l, a.1 < 2^n) ∧
  (∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a.2 = b.2) ∧
  (0 ≤ s.2.1 ∧ s.2.1 ≤ l.length*θ) ∧
  (∀ r, s.1 = some r → ∃ b ∈ l, b.2 = r) ∧
  (∀ a ∈ l, 0 ≤ price n s.2.2 a.1 ∧ price n s.2.2 a.1 ≤ s.2.1 ∧
    ∃ r, s.1 = some r ∧ a.2 ≤ r ∧ span θ (r-a.2) (s.2.1-price n s.2.2 a.1)) ∧
  ∀ a ∈ l, ∀ b ∈ l, b.2 ≤ a.2 →
    span θ (a.2-b.2) (price n s.2.2 a.1 - price n s.2.2 b.1)

theorem Good.bound (h : Good n θ l s) (hp : 0 ≤ θ) (hs : ∀ b ∈ l, b.2 ≤ a.2) :
    s.2.1 ≤ change θ s a ∧ change θ s a ≤ (l.length+1:ℕ)*θ := by
  obtain ⟨-, -, hh,hr,-⟩ := h
  unfold change
  have hz : 0 ≤ s.1.elim 0 (fun r => min θ (a.2-r)) ∧
      s.1.elim 0 (fun r => min θ (a.2-r)) ≤ θ := by
    cases he : s.1 with
    | none => exact ⟨le_rfl,hp⟩
    | some r =>
      obtain ⟨b,hb,rfl⟩ := hr r he
      exact ⟨le_min hp (sub_nonneg.mpr (hs b hb)),min_le_left _ _⟩
  push_cast
  rw [add_mul,one_mul]
  exact ⟨le_add_of_nonneg_right hz.1,add_le_add hh.2 hz.2⟩

theorem Good.versus (h : Good n θ l s) (hp : 0 ≤ θ)
    (hs : ∀ b ∈ l, b.2 ≤ a.2) (hb : b ∈ l) :
    span θ (a.2-b.2) (change θ s a - price n s.2.2 b.1) := by
  obtain ⟨r,hr,hb',hd⟩ := (h.2.2.2.2.1 b hb).2.2
  obtain ⟨c,hc,rfl⟩ := h.2.2.2.1 r hr
  rw [change,hr,Option.elim_some]
  have he : span θ (a.2-c.2) (min θ (a.2-c.2)) := ⟨le_rfl,min_le_right _ _⟩
  convert he.add hd hp (sub_nonneg.mpr (hs _ hc)) (sub_nonneg.mpr hb') using 1 <;> ring

theorem span.equal (hp : 0 ≤ θ) (h : span θ 0 y) : y = 0 := by
  exact le_antisymm h.2 ((min_eq_right hp).ge.trans h.1)

theorem Good.step (h : Good n θ l s) (hp : 0 ≤ θ)
    (hs : ∀ b ∈ l, b.2 ≤ a.2) (ha : a.1 < 2^n) (he : ∀ b ∈ l, b.1 = a.1 → b.2 = a.2) :
    Good n θ (l ++ [a]) (update n θ s a) := by
  let r := update n θ s a
  have hc := h.bound hp hs
  have hh : price n r.2.2 a.1 = change θ s a := by
    simp only [r,update,put,price,lookup,get_set_self,Option.getD_some]
  have hv (b : Entry) (hb : b ∈ l) : price n r.2.2 b.1 = price n s.2.2 b.1 := by
    by_cases e : b.1 = a.1
    · have ht := h.versus hp hs hb
      rw [he _ hb e,sub_self] at ht
      rw [e,hh]
      rw [sub_eq_zero.mp (span.equal hp ht),e]
    · simp only [r,update,put,price,lookup,get_set_ne _ _ _ ha (h.1 _ hb) e]
  have hz := h.2.2.1
  refine ⟨?_,?_,⟨hz.1.trans hc.1,by simpa only [List.length_append,List.length_singleton] using hc.2⟩,
    ?_,?_,?_⟩
  · simp only [List.mem_append,List.mem_singleton]
    rintro _ (hb|rfl)
    · exact h.1 _ hb
    · exact ha
  · simp only [List.mem_append,List.mem_singleton]
    rintro b (hb|rfl) c (hc'|rfl) hd
    · exact h.2.1 _ hb _ hc' hd
    · exact he _ hb hd
    · exact (he _ hc' hd.symm).symm
    · rfl
  · intro x hx
    exact ⟨a,by simp,Option.some.inj hx⟩
  · change ∀ b ∈ l ++ [a], 0 ≤ price n r.2.2 b.1 ∧ _
    simp only [List.mem_append,List.mem_singleton]
    rintro b (hb|rfl)
    · have hx := h.2.2.2.2.1 _ hb
      refine ⟨by rw [hv b hb]; exact hx.1,?_,a.2,rfl,hs _ hb,?_⟩
      · change price n r.2.2 b.1 ≤ change θ s a
        rw [hv b hb]; exact hx.2.1.trans hc.1
      · change span θ _ (change θ s a - price n r.2.2 b.1)
        rw [hv b hb]; exact h.versus hp hs hb
    · refine ⟨by rw [hh]; exact hz.1.trans hc.1,hh.le,b.2,rfl,le_rfl,?_⟩
      change span θ _ (change θ s b - price n r.2.2 b.1)
      rw [hh,sub_self,sub_self]; exact span.zero hp
  · change ∀ b ∈ l ++ [a], ∀ c ∈ l ++ [a], c.2 ≤ b.2 →
      span θ _ (price n r.2.2 b.1 - price n r.2.2 c.1)
    simp only [List.mem_append,List.mem_singleton]
    rintro b (hb|rfl) c (hc'|rfl) hd
    · rw [hv b hb,hv c hc']; exact h.2.2.2.2.2 _ hb _ hc' hd
    · have ht := h.versus hp hs hb
      have eq := le_antisymm (hs _ hb) hd
      rw [eq,sub_self] at ht
      rw [hv b hb,hh,eq,sub_eq_zero.mp (span.equal hp ht),sub_self,sub_self]
      exact span.zero hp
    · rw [hh,hv c hc']; exact h.versus hp hs hc'
    · rw [sub_self,sub_self]; exact span.zero hp

end
end WM.Robust.Compress
