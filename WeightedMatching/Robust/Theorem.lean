import WeightedMatching.Robust.Trial

/-! Lemma A from the first price and the terminal states of the halving
chains. The comparison set and the comparison price never enter the
definition of the chosen output. -/
namespace WM.Robust
open Scale Lift
noncomputable section

variable {ι V : Type} [DecidableEq ι]

structure Guarantee (G : Net ι V) (k A L : ℕ) (q : Vec V) (U : Finset ι) : Prop where
  sub : U ⊆ G.E
  card : U.card ≤ maxSize A L k
  all : ∀ B ⊆ G.E, B.card ≤ k → ∀ x, cost G U q ≤ 2*loss A L*cost G B x

structure Winner (G : Net ι V) (k A L : ℕ) (M θ : ℝ)
    (p : Vec V) (F : Finset ι) (q : Vec V) (U : Finset ι) : Prop where
  sub : U ⊆ G.E
  card : U.card ≤ maxSize A L k
  baseline : cost G U q ≤ cost G F p
  candidates : 0 < θ → ∀ i ≤ 12*L, ∃ z,
    Trial (rest G F p) k A L M (trial M θ i) z ∧
    ((F ∪ saturated (rest G F p) (trial M θ i) z).card ≤ maxSize A L k →
      cost G U q ≤ cost G (F ∪ saturated (rest G F p) (trial M θ i) z) (p+z))

variable {G : Net ι V} {k A L : ℕ} {M θ : ℝ} {p q : Vec V} {U F : Finset ι}

theorem robust (b : Size G M k) (hm : M = 2^L) (ha : 0 < A)
    (h : First G k A p F θ) (w : Winner G k A L M θ p F q U) :
    Guarantee G k A L q U := by
  refine ⟨w.sub,w.card,?_⟩
  intro B hs hb x
  have hn := cost_nn b.pos B x
  rcases le_total (M^5*θ) (cost G B x) with hd|hd
  · apply w.baseline.trans
    apply ((h.cost b).trans hd).trans
    have hl : 1 ≤ (loss A L:ℝ) := by
      exact_mod_cast (show 1 ≤ loss A L by change 0 < loss A L; unfold loss; positivity)
    exact le_mul_of_one_le_left hn (by linarith)
  · rcases h.nonneg.eq_or_lt with he|ht
    · apply (w.baseline.trans (h.cost b)).trans
      rw [← he,mul_zero]
      positivity
    obtain ⟨i,hi,h₀,h₁⟩ := bracket hm b.spare b.budget ht (h.theta ha b hs hb x) hd
    obtain ⟨z,hz,hc⟩ := w.candidates ht i hi
    have hm' : 0 < M := by linarith [b.one]
    have ht' : 0 < trial M θ i := by unfold trial; positivity
    obtain ⟨hs',he⟩ := hz.accepted b ht' hb h₀ h₁ h.small
    exact (hc hs').trans he

end
end WM.Robust
