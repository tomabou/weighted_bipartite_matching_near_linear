import WeightedMatching.Repair.Change
namespace WM.Route.Repair
open Cut Finset

def combined (m n : Mass) : Mass := fun v => m v+n v
def trim (V : Verts) (m : Mass) : Mass := fun v => if v ∈ V then m v else 0

variable {V U S : Verts} {E F : Edges} {m γ r m' γ' r' : Mass} {b k c : ℕ}
  {l : Walks} {v : ℕ}

theorem volume_add (m n : Mass) (S : Verts) : volume (combined m n) S = volume m S + volume n S :=
  sum_add_distrib

theorem volume_ext {m n : Mass} (h : ∀ v ∈ S, m v = n v) : volume m S = volume n S :=
  sum_congr rfl h

theorem volume_trim (m : Mass) (V S : Verts) : volume (trim V m) S = volume m (S ∩ V) := by
  simp only [volume,trim,← sum_filter,filter_mem_eq_inter]

theorem trim_same (m : Mass) (V : Verts) : ∀ v ∈ V, trim V m v = m v :=
  fun _ hv => if_pos hv

theorem Located.zero (h : Located V l) (hv : v ∉ V) : degree l v = 0 := by
  rw [degree,freq,Trie.segment,List.filter_eq_nil_iff.mpr]
  · rfl
  intro a ha he
  exact hv (of_decide_eq_true he ▸ h _ ha)

theorem Located.inter (h : Located V l) (S : Verts) :
    boundary l (S ∩ V) = boundary l S := by
  unfold boundary Game.cost
  apply congrArg List.length
  apply List.filter_congr
  intro e he
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp he
  simp [Game.cross,Game.link,(h.ends hs).1,(h.ends hs).2]

theorem Certificate.ext (h : Certificate V E m γ b k c r l)
    (hm : ∀ v ∈ V, m' v = m v) (hr : ∀ v ∈ V, r' v = r v)
    (hg : ∀ v ∈ V, γ' v = γ v) :
    Certificate V E m' γ' b k c r' l := by
  refine ⟨h.inside,h.paths,?_,?_⟩
  · intro v hv; rw [hr _ hv,hm _ hv]; exact h.bound v hv
  · intro S hs hl
    rw [volume_ext (fun v hv => hm v (hs hv)),volume_ext (m := r') (fun v hv => hr v (hs hv))]
    rw [Light,volume_ext (fun v hv => hg v (hs hv)),
      volume_ext (m := γ') (fun v hv => hg v (sdiff_subset hv))] at hl
    exact h.cut _ hs hl

theorem Certificate.grow (h : Certificate V E m γ b k c r l)
    (hb : 1 ≤ b) (hk : 1 ≤ k) (hu : V ⊆ U) (hf : E ⊆ F) (n : Mass) :
    Certificate U F (combined (trim V m) n) (trim V γ) b k c (combined (trim V r) n) l := by
  refine ⟨fun _ ha => hu (h.inside _ ha),⟨fun _ ha => Greedy.Walk_sub (h.paths.walk _ ha) hf,
    h.paths.load⟩,?_,?_⟩
  · intro v _
    have hh := Nat.le_mul_of_pos_left (n v) hb
    rw [combined,combined,mul_add]
    by_cases hv : v ∈ V
    · rw [trim_same _ _ _ hv,trim_same _ _ _ hv]; have := h.bound v hv; omega
    · simp [h.inside.zero hv,trim,hv,hh]
  · intro S hs hl
    have he : (U \ S) ∩ V = V \ (S ∩ V) := by
      ext v
      by_cases hv : v ∈ V
      · simp [hv,hu hv]
      · simp [hv]
    rw [Light,volume_trim,volume_trim,he] at hl
    have ht := h.cut (S ∩ V) inter_subset_right hl
    rw [h.inside.inter] at ht
    rw [volume_add,volume_trim,volume_add,volume_trim,← add_assoc,mul_add]
    exact Nat.add_le_add ht (Nat.le_mul_of_pos_left _ hk)

end WM.Route.Repair
