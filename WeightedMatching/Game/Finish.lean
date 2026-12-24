import WeightedMatching.Game.Partners

/-! The finishing rounds preserve a scaled inequality on the core.
After enough doublings the exceptional contribution can be absorbed. -/
namespace WM.Route.Game
open Greedy (Pair)
open Finset

abbrev Phase := List ℕ × List ℕ × ℕ
def force (p : Phase) := p.1++p.2.1
def more (a : ℕ) (p : Phase) :=
  !(decide (2*a ≤ p.2.2)) && p.2.1.head?.isSome

def revise (n a : ℕ) (p : Phase) (l : Links) :=
  if more a p then (p.1,expand n p.2.1 l,p.2.2+p.2.2) else p

structure Stage (V : Verts) (g : Links) (a b : ℕ) (p : Phase) : Prop where
  pos : 0 < p.2.2
  le : a ≤ b
  one : 0 < b
  outside : p.1.Nodup
  included : p.1.toFinset ⊆ V
  small : 3*p.1.length ≤ V.card
  nodup : p.2.1.Nodup
  internal : p.2.1.toFinset ⊆ V \ p.1.toFinset
  space : 2*(p.1.length+p.2.1.length) ≤ V.card
  budget : 24*a*p.2.1.length ≤ p.2.2*V.card
  bound : ∀ S, let U := V \ p.1.toFinset
    count U S ≤ (U \ S).card →
    p.2.2*count U S ≤ p.2.2*b*cost g S + a*count p.2.1.toFinset S

variable {V S : Verts} {r : Pair} {l g : Links} {n a b : ℕ} {p : Phase}

theorem Stage.force_ok (h : Stage V g a b p) :
    (force p).Nodup ∧ (force p).toFinset ⊆ V ∧ 2*(force p).length ≤ V.card := by
  refine ⟨List.nodup_append.mpr ⟨h.outside,h.nodup,?_⟩,?_,?_⟩
  · intro u hu v hv he; subst u
    exact (mem_sdiff.mp (h.internal (List.mem_toFinset.mpr hv))).2 (List.mem_toFinset.mpr hu)
  · rw [force,List.toFinset_append]
    exact union_subset h.included (h.internal.trans sdiff_subset)
  · rw [force,List.length_append]; exact h.space

theorem more_iff : more a p ↔ p.2.2 < 2*a ∧ p.2.1 ≠ [] := by
  unfold more; cases p.2.1 <;> simp

theorem next_size (a i z u s : ℕ) (ha : i < 2*a) (hc : 3*u ≤ s) (he : 24*a*z ≤ i*s) :
    2*(u+2*z) ≤ s := by
  have hh := he.trans (Nat.mul_le_mul_right _ ha.le)
  have hl : 12*z ≤ s := by
    have hp : 0 < 2*a := by omega
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,show 2*a*12 = 24*a by omega]; exact hh
  omega

theorem step_bound (a b i c t f u v : ℕ) (hi : 0 < i) (hab : a ≤ b)
    (h : i*t ≤ i*b*c + a*u) (hz : 2*u ≤ v+f) :
    (i+i)*t ≤ (i+i)*b*(f+c) + a*v := by
  have he := Nat.mul_le_mul_left a hz
  have hf := Nat.mul_le_mul_right f (hab.trans (Nat.le_mul_of_pos_left b hi))
  ring_nf at *
  omega

theorem Stage.continue (h : Stage V g a b p) (hf : Fit n V) (hs : Split V r)
    (hr : Response r l) (hw : (force p).toFinset ⊆ r.1.toFinset)
    (hm : more a p) :
    Stage V (l++g) a b (revise n a p l) ∧
    (revise n a p l).2.1.length = 2*p.2.1.length ∧
    (revise n a p l).2.2 = 2*p.2.2 := by
  rw [force,List.toFinset_append] at hw
  have hx := union_subset_iff.mp hw
  have hb := double hf hs hr h.nodup hx.2
  have hz : (expand n p.2.1 l).toFinset ⊆ V \ p.1.toFinset := by
    intro i hi
    refine mem_sdiff.mpr ⟨hb.1.contained hi,?_⟩
    rw [expand,List.toFinset_append] at hi
    rcases mem_union.mp hi with ha|ha
    · exact (mem_sdiff.mp (h.internal ha)).2
    · exact fun hc => disjoint_left.mp hs.disjoint (hx.1 hc) (hb.2 ha)
  rw [revise,if_pos hm]
  dsimp only
  have := h.pos
  refine ⟨⟨by dsimp; omega,h.le,h.one,h.outside,h.included,h.small,hb.1.nodup,hz,?_,?_,?_⟩,
    hb.1.size,(two_mul _).symm⟩
  · dsimp only; rw [hb.1.size]; exact next_size _ _ _ _ _ (more_iff.mp hm).1 h.small h.budget
  · dsimp only; rw [hb.1.size,add_mul]
    have := h.budget
    rw [show 24*a*(2*p.2.1.length) = 24*a*p.2.1.length+24*a*p.2.1.length by ring]
    omega
  · intro S _ hu
    rw [cost_append]
    exact step_bound _ _ _ _ _ _ _ _ h.pos h.le (h.bound _ hu) (hb.1.bound _)

theorem absorb (a b x c i z : ℕ) (hi : 0 < i)
    (h : i*x ≤ i*b*c+a*z) (hs : z ≤ x) (he : 2*a ≤ i ∨ z = 0) : x ≤ 2*b*c := by
  have hl : 2*a*z ≤ i*x := by
    rcases he with he|rfl
    · exact Nat.mul_le_mul he hs
    · simp
  apply Nat.le_of_mul_le_mul_left _ hi
  ring_nf at *
  omega

theorem Stage.final (h : Stage V g a b p) (hg : Inside V g) (hs : Split V r)
    (hr : Response r l) (hw : (force p).toFinset ⊆ r.1.toFinset) (hm : ¬more a p) :
    Expansion V (l++g) (4*b) := by
  rw [force,List.toFinset_append] at hw
  have ha := (union_subset_iff.mp hw).1
  have hl : Inside V (l++g) := fun _ he =>
    (List.mem_append.mp he).elim ((hr.cover hs).inside _) (hg _)
  apply expansion_of_smaller (U := V \ p.1.toFinset) hl sdiff_subset
  intro S hu
  have ht := absorb a b _ _ _ _ h.pos (h.bound S hu) (count_mono h.internal S) (by
    by_cases he : 2*a ≤ p.2.2
    · exact .inl he
    · have hz : p.2.1 = [] := by
        by_contra hz; exact hm (more_iff.mpr ⟨lt_of_not_ge he,hz⟩)
      right; simp [count,hz])
  have := hr.outside hs ha S
  have := Nat.le_mul_of_pos_left (cost l S) h.one
  rw [← count_decomp h.included,cost_append]
  ring_nf at *
  omega

end WM.Route.Game
