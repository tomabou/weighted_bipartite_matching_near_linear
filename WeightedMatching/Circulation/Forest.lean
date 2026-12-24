import WeightedMatching.Circulation.Flux

/-! A reached vertex stores an alternative table. The table realizes a
unit transfer to that vertex. Changes are confined to tight edges with
both endpoints in the current search forest. -/
namespace WM.Circ
open Scale
noncomputable section

def vertices (E : G) := (E.map (fun e => src e.1) ++ E.map (fun e => dst e.1)).toFinset

structure Alt (n : ℕ) (E : G) (C : Table) (a : A) (s : Search ℝ) (v : ℕ) (t : Table) : Prop where
  cap : ∀ f ∈ E, total n t f = total n C f
  balance : ∀ z, flux n E t z = flux n E C z + 2*(z (head a) - z v)
  support : ∀ f ∈ E, caps n t f ≠ caps n C f →
    known s.1 (src f.1) ∧ known s.1 (dst f.1) ∧ red n s.2 f = 0

structure Inv (n : ℕ) (E : G) (C : Table) (a : A) (s : Search ℝ) : Prop where
  fit : Fit n E
  mem : a.1 ∈ E
  dual : Dual n E C s.2
  gap : 0 ≤ gain n s.2 a
  root : known s.1 (head a)
  subset : ∀ v, known s.1 v → v ∈ vertices E
  paths : ∀ v t, lookup s.1 v = some t → Alt n E C a s v t

variable {n i : ℕ} {E : G} {C t : Table} {a b : A} {p : P} {s : Search ℝ} {e f : I}

theorem head_mem (ha : a.1 ∈ E) : head a ∈ vertices E := by
  simp only [head,vertices,List.mem_toFinset,List.mem_append]
  split
  · exact .inr (List.mem_map.mpr ⟨_,ha,rfl⟩)
  · exact .inl (List.mem_map.mpr ⟨_,ha,rfl⟩)

theorem Inv.bound (h : Inv n E C a s) : ∀ v, known s.1 v → v < 2^n := by
  intro v hv
  rcases List.mem_append.mp (List.mem_toFinset.mp (h.subset _ hv)) with h'|h'
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h'
    exact h.fit.src_lt he
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h'
    exact h.fit.dst_lt he

theorem Inv.begin (h : Fit n E) (hE : e ∈ E) (hd : Dual n E C p) :
    Inv n E C (orient n p e) ([(head (orient n p e),C)],p) := by
  let a := orient n p e
  refine ⟨h,hE,hd,?_,by simp [known],?_,?_⟩
  · simp only [gain,orient,decide_eq_true_eq]; split <;> linarith
  · intro v hv
    simp only [known,List.map_cons,List.map_nil,List.mem_singleton] at hv
    rw [hv]
    exact head_mem hE
  · intro v t ht
    have hv := knows ht
    simp only [known,List.map_cons,List.map_nil,List.mem_singleton] at hv
    subst v
    have htc : C = t := by simpa [lookup] using ht
    subst t
    exact ⟨fun _ _ => rfl,fun z => by ring,fun _ _ hn => (hn rfl).elim⟩

theorem gain_zero (h : gain n p b = 0) : red n p b.1 = 0 := by
  unfold gain at h
  split at h <;> linarith

theorem red_zero (h : red n p b.1 = 0) : gain n p b = 0 := by
  simp [gain,h]

theorem same_edges {R : Front} (h : known R (src e.1)) (h' : known R (dst e.1)) (hb : b.1 = e) :
    known R (tail b) ∧ known R (head b) := by
  simp only [head,tail,hb]
  split <;> exact ⟨by assumption,by assumption⟩

theorem Alt.boundary {v : ℕ} (h : Alt n E C a s v t) (hb : b.1 ∈ E) (hn : ¬known s.1 (head b)) :
    caps n t b.1 = caps n C b.1 := by
  by_contra hne
  have hu := h.support _ hb hne
  exact hn (same_edges hu.1 hu.2.1 rfl).2

theorem Inv.gain_shift (h : Inv n E C a s) (hb : b.1 ∈ E) (d : ℝ) :
    gain n (shift n s.1 s.2 d) b = gain n s.2 b +
      (if tail b ∈ s.1.map Prod.fst then d else 0) - (if head b ∈ s.1.map Prod.fst then d else 0) := by
  simp only [gain,red,tail,head,shift_val _ _ (h.fit.src_lt hb) _ _ h.bound,
    shift_val _ _ (h.fit.dst_lt hb) _ _ h.bound]
  split_ifs <;> ring

theorem Inv.gap_shift (h : Inv n E C a s) (hn : ¬known s.1 (tail a)) (d : ℝ) :
    gain n (shift n s.1 s.2 d) a = gain n s.2 a - d := by
  have hr := h.root
  unfold known at hn hr
  rw [h.gain_shift h.mem,if_neg hn,if_pos hr,add_zero]

theorem Inv.support_shift (h : Inv n E C a s) {v : ℕ} (ht : Alt n E C a s v t)
    (d : ℝ) (hf : f ∈ E) (hne : caps n t f ≠ caps n C f) :
    known s.1 (src f.1) ∧ known s.1 (dst f.1) ∧ red n (shift n s.1 s.2 d) f = 0 := by
  obtain ⟨hu,hv,hz⟩ := ht.support f hf hne
  refine ⟨hu,hv,?_⟩
  have he := h.gain_shift (b := (f,true)) hf d
  unfold known at hu hv
  simp only [tail,head,if_true,if_pos hu,if_pos hv,add_sub_cancel_right] at he
  exact he.trans hz

theorem Inv.dual_shift (h : Inv n E C a s) {d : ℝ} (hd : 0 ≤ d)
    (hle : ∀ b : A, b.1 ∈ E → eligible n C s.1 b → gain n s.2 b + d ≤ 0) :
    Dual n E C (shift n s.1 s.2 d) := by
  intro b hb hl
  rw [h.gain_shift hb]
  have hg := h.dual _ hb hl
  split_ifs with ht hh hh <;> try linarith
  rw [sub_zero]
  exact hle b hb ((eligible_iff _ _ _ _).mpr ⟨hl,ht,hh⟩)

end
end WM.Circ
