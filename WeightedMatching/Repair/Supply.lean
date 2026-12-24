import WeightedMatching.Repair.Top
namespace WM.Route.Repair
open Cut Finset Tally

def copies (k : ℕ) (l : Source) := l.flatMap (List.replicate k)
def supply (s : Scene) (a : Level) := copies (mult (law s)) (list (width s) a.2)
def job (s : Scene) (a : Level) (u : ℕ) : Cut.Config :=
  ((graph s,supply s a,reserve s,weight s),u / (8*margin (law s)),ratio (law s),radius (law s))
def Safe (s : Scene) (a : Level) (i : ℕ) := margin (law s)*count a < scale s i

variable {p : Rule} {s : Scene} {V U : Verts} {E : Edges} {m γ r : Mass} {a : Level}
  {g d j i b c k : ℕ} {q : Source} {l y : Walks}

theorem freq_copies (k : ℕ) (l : Source) (v : ℕ) :
    freq (copies k l) v = k*freq l v := by
  have hr : ∀ t : Token, freq (List.replicate k t) v = k*(if t.1 = v then 1 else 0) := by
    intro t
    induction k with
    | zero => simp [freq,Trie.segment]
    | succ k ih => rw [List.replicate_succ,freq_cons,ih,add_mul,one_mul]
  induction l with
  | nil => simp [copies,freq,Trie.segment]
  | cons a l ih => rw [copies,List.flatMap_cons,← copies,freq_append,ih,hr,freq_cons,mul_add,add_comm]

theorem Within.copies (h : Cut.Within V q) (k : ℕ) : Cut.Within V (Repair.copies k q) := by
  intro t ht
  obtain ⟨u,hu,hh⟩ := List.mem_flatMap.mp ht
  rw [(List.mem_replicate.mp hh).2]; exact h _ hu

theorem supply_eq (s : Scene) (a : Level) :
    (supply s a).length = mult (law s) * (list (width s) a.2).length := by
  unfold supply copies
  rw [flat_length]; simp [List.sum_replicate,mul_comm]

theorem source_info (hr : Rep (width s) a.2 V r) :
    Within V (supply s a) ∧ (∀ v ∈ V, freq (supply s a) v = mult (law s)*r v) ∧
    (supply s a).length = mult (law s)*count a := by
  obtain ⟨hu,hs,hf⟩ := hr.enumerate
  refine ⟨Within.copies hs _,fun v hv => ?_,?_⟩
  · rw [supply,freq_copies,hf _ hv]
  · rw [supply_eq,hu,← hr.size]; rfl

theorem Safe.zero (h : Safe s a 0) (hp : Rules (law s) g d) : count a = 0 := by
  have ht := (Nat.le_mul_of_pos_left _ hp.margin_pos).trans_lt h
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (ht.trans_le (min_le_right _ _)))

theorem Safe.small (h : Safe s a i) (ha : Good (law s) V E m γ j a) :
    2*(supply s a).length ≤ size s := by
  obtain ⟨r,l,hr,_⟩ := ha
  have hx := (show margin (law s)*count a < scale s i from h).le.trans (min_le_left _ _)
  rw [(source_info (s := s) (a := a) hr).2.2]
  unfold margin at hx; ring_nf at *; omega

theorem Safe.bound (h : Safe s a (i+1)) (hs : SceneOK s V E m g d)
    (ha : Good (law s) V E m γ j a) :
    (supply s a).length ≤ base (law s)*scale s i := by
  obtain ⟨r,l,hr,_⟩ := ha
  rw [(source_info (s := s) (a := a) hr).2.2]
  have hx := (show margin (law s)*count a < scale s (i+1) from h).le.trans (hs.scale_succ i)
  unfold margin at hx; ring_nf at *; omega

theorem SceneOK.ready (h : SceneOK s V E m g d) (hj : j ≤ d)
    (ha : Good (law s) V E m γ j a) (hu : Safe s a i) :
    Ready (graph s) V E (supply s a) (reserve s) (weight s) (demandAt (law s) d)
      (ratio (law s)) (logOf (law s)) (radius (law s)) := by
  have hm := hu.small ha
  rw [h.size] at hm
  obtain ⟨r,l,hr,_,hc,_⟩ := ha
  obtain ⟨hi,he,_⟩ := source_info (s := s) (a := a) hr
  refine ⟨h.layout,h.mode,hi,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v hv; rw [← h.index,h.slots _ hv]; exact h.measure _ hv
  · intro v hv; rw [h.slots _ hv]; exact h.positive _ hv
  · intro v hv; rw [h.slots _ hv]; exact h.rows _ hv
  · intro v hv; rw [he _ hv,h.slots _ hv,demandAt,add_mul,mul_assoc]
    have hh := (hc.weaken (h.params.degree_mono hj) le_rfl le_rfl).bound v hv
    exact (Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans hh)).trans (Nat.le_add_right _ _)
  · rw [h.cap]; exact h.params.room
  · refine ⟨?_,by decide,h.params.ratio,?_,h.range.radius⟩
    · intro v hv; rw [h.slots _ hv]; exact h.degrees _ hv
    · rw [volume_ext h.slots]; exact h.range.bound
  · rw [h.height]; omega
  · rw [volume_ext h.slots]; exact hm

theorem SceneOK.failure (h : SceneOK s V E m g d) {w : List ℕ} {t : ℕ}
    (hf : Scan.Found V E (free (graph s) (reserve s)) (ratio (law s)) w)
    (ht : t/(8*margin (law s)) < demandAt (law s) d*volume (free (graph s) (reserve s)) w.toFinset) :
    Failure (law s) V E m d t w := by
  have he := volume_ext (S := w.toFinset) (fun v hv => h.slots v (hf.sub hv))
  rw [he] at ht
  refine ⟨⟨hf.nodup,hf.sub,he ▸ hf.nonempty,?_,?_⟩,?_⟩
  · rw [← he,← volume_ext h.slots]; exact hf.light
  · rw [Sparse,← he]; exact hf.sparse
  · have hp := h.params.margin_pos
    have := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 8*margin (law s))).mp ht
    unfold penalty; ring_nf at *; omega

end WM.Route.Repair
