import WeightedMatching.Robust.Term

/-! One common shift is sufficient for all edges at a scale, including
a mixture of saturated and unsaturated coefficients. -/
namespace WM.Robust
open Scale Lift Expansion Intervals
noncomputable section

variable {ι V : Type}

def finishCost (G : Net ι V) (u : Vec ι) (p : Vec V) :=
  ∑ e ∈ G.E, clipped (u e) (G.res p e)

def stage (G : Net ι V) (u : Vec ι) (t : ℝ) (p : Vec V) :=
  finishCost G (fun e => Robust.slope (u e) t) p

def U (G : Net ι V) (u : Vec ι) (t : ℝ) (p : Vec V) :=
  ∑ e ∈ G.E, localCost (u e) t (G.res p e)

def rounded (L : ℝ) (p f y : Vec V) (ξ : ℝ) : Vec V :=
  fun v => f v + snap L (p v - f v) (y v) ξ

def changes (X : Finset V) (L : ℝ) (p f y : Vec V) :=
  insert 0 ((X.image fun v => mark L (p v - f v) (y v)).filter (· < L))

structure Grid (X : Finset V) (L : ℝ) (p f y : Vec V) : Prop where
  pos : 0 < L
  aligned : ∀ v ∈ X, Aligned L (p v - f v) (y v)

variable {G : Net ι V} {X : Finset V} {L t : ℝ} {p f y : Vec V} {u : Vec ι}

theorem Grid.contains (g : Grid X L p f y) {v : V} (hv : v ∈ X) :
    mark L (p v-f v) (y v) ∈ changes X L p f y ∨ mark L (p v-f v) (y v) = L := by
  rcases (g.aligned v hv).le.eq_or_lt with h|h
  · exact .inr h
  exact .inl (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v,hv,rfl⟩,h⟩))

theorem Grid.range (g : Grid X L p f y) :
    ∀ ξ ∈ changes X L p f y, 0 ≤ ξ ∧ ξ < L := by
  intro ξ h
  rcases Finset.mem_insert.mp h with rfl|h
  · exact ⟨le_rfl,g.pos⟩
  obtain ⟨h',hξ⟩ := Finset.mem_filter.mp h
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h'
  exact ⟨(g.aligned v hv).pos.le,hξ⟩

theorem U_le (hp : ∀ e ∈ G.E, 0 ≤ u e) (ht : 0 < t) (x : Vec V) :
    U G u t x ≤ finishCost G u x := Finset.sum_le_sum fun _ he => local_le (hp _ he) ht _

theorem stage_first (G : Net ι V) (ht : 0 < t)
    (h : ∀ e ∈ G.E, 1/t ≤ u e) (p : Vec V) : stage G u t p = U G u t p := by
  unfold stage finishCost U
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [clipped,localCost,Robust.slope,min_eq_right (h _ he),rho,
    mul_min_of_nonneg _ _ (one_div_pos.mpr ht).le,one_div_mul_cancel ht.ne']

theorem stage_last (G : Net ι V) (h : ∀ e ∈ G.E, u e ≤ 1/t) (p : Vec V) :
    stage G u t p = finishCost G u p :=
  by unfold stage finishCost; apply Finset.sum_congr rfl; intro i hi; simp only [Robust.slope,min_eq_left (h i hi)]

theorem Grid.one_edge (g : Grid X (2*t) p f y) {w : Vec ℝ}
    (hw : Exact (changes X (2*t) p f y) (2*t) w) (hc : Closed G X)
    {e : ι} (he : e ∈ G.E) (u : ℝ) (hu : 0 ≤ u) :
    area (changes X (2*t) p f y) w (fun ξ =>
      clipped (Robust.slope u t) (G.res (rounded (2*t) p f y ξ) e)) ≤
    2*t*(clipped (Robust.slope u (2*t)) (G.res p e) + 2*localCost u t (G.res f e)) := by
  let a := G.D.tail e
  let b := G.D.head e
  let F := gap (2*t) (p a - f a) (y a) (p b - f b) (y b)
  obtain ⟨ha,hb⟩ := hc e he
  have h₁ (ξ : ℝ) : G.res (rounded (2*t) p f y ξ) e = G.res f e - F ξ := by
    simp only [F,a,b,gap,rounded,Net.res,Tree.Ends.B]
    ring
  have h₂ : G.res f e - G.res p e = (p a - f a) - (p b - f b) := by
    simp only [a,b,Net.res,Tree.Ends.B]
    ring
  have hx := g.aligned _ ha
  have hy := g.aligned _ hb
  simp only [h₁]
  apply term_bound hu (by linarith only [g.pos]) hw F
  · exact fun _ _ => gap_large hx hy _
  · rw [h₂]; exact fun _ hξ => gap_close hx hy (g.range _ hξ)
  · rw [h₂]; exact gap_integral hw g.range hx hy (g.contains ha) (g.contains hb)

theorem common_shift (g : Grid X (2*t) p f y) (hc : Closed G X)
    (hu : ∀ e ∈ G.E, 0 ≤ u e) : ∃ ξ ∈ changes X (2*t) p f y,
      stage G u t (rounded (2*t) p f y ξ) ≤ stage G u (2*t) p + 2 * U G u t f := by
  let S := changes X (2*t) p f y
  have hz : 0 ∈ S := Finset.mem_insert_self _ _
  obtain ⟨w,hw⟩ := intervals (L := 2*t) hz (fun _ hi => ⟨(g.range _ hi).1,(g.range _ hi).2.le⟩)
  refine hw.best g.pos ⟨0,hz⟩ (fun ξ => stage G u t (rounded (2*t) p f y ξ)) ?_
  unfold stage finishCost U
  rw [area_sum S w G.E (fun e ξ => clipped (Robust.slope (u e) t)
    (G.res (rounded (2*t) p f y ξ) e)),Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ he => g.one_edge hw hc he _ (hu _ he))

end
end WM.Robust
