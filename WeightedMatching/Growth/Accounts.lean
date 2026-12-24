import WeightedMatching.Growth.Level
namespace WM.Growth
open Chain (plan)
open Stage (Limits Fees)
noncomputable section

variable {D J r : ℕ} {p : ℕ → Limits} {f : ℕ → Fees}
namespace Level
variable (h : Level D J (r+1) p) (b : Costs D J r f)
include h b

theorem factor : Bound D r (fun L => (plan D J r (p L)).factor (f L)) :=
  (h.localRate.mul ((b.gain.plus 20).plus 1)).cast (by omega)
theorem gainCost : Bound D (r+1) (fun L => (plan D J r (p L)).gainCost (f L)) :=
  (((h.factor b).mul (h.assembly.plus 1)).add h.localRate).cast (by omega)
theorem editCost : Bound D (editDegree J r) (fun L => (plan D J r (p L)).editCost (f L)) := by
  have h₁ := (h.gainCost b).times 3
  have h₂ := b.edit.plus 20
  have h₃ := ((h₂.times 2).times 2).mul h.marks
  exact ((h₁.add h₃).add h₂).cast (by unfold editDegree; omega)
theorem prepare : Bound D (buildDegree J (r+1)) (fun L => (plan D J r (p L)).prepare (f L)) := by
  have h₁ := ((h.launch.add (h.total.times 4)).plus 10)
  have h₂ := (h.factor b).mul h₁
  exact ((h.priceCost.add h₂).add b.build).cast (by
    unfold buildDegree sizeDegree; rw [Nat.mul_succ J r]; omega)
theorem setupCost : Bound D (buildDegree J (r+1)) (fun L => (plan D J r (p L)).launch (f L)) := by
  have h₁ := ((h.editCost b).plus 100).mul h.exceptions
  exact (((h.prepare b).add h₁).plus 500).cast (by
    unfold buildDegree editDegree sizeDegree; rw [Nat.mul_succ J r]; omega)
theorem wipeCost : Bound D (sizeDegree J (r+1)) (fun L => (plan D J r (p L)).wipeCost (f L)) :=
  ((((h.index.plus 1).times 4000).mul ((h.total.add h.cap).plus 1)).add b.wipe).cast
    (by unfold sizeDegree; rw [Nat.mul_succ J r]; omega)
theorem resetCost : Bound D (editDegree J (r+1)) (fun L => (plan D J r (p L)).resetCost (f L)) := by
  have h₁ := (((h.setupCost b).add ((h.wipeCost b).times 2)).plus 10000)
  refine ((h₁.divRoot J r ?_).plus 1).swap ?_
  · unfold sizeDegree buildDegree editDegree; rw [Nat.mul_succ J r]; omega
  · intro L
    have hh : (plan D J r (p L)).j=Chain.term D J r L := by
      simp only [plan,Chain.length,Chain.req,h.exact]
    rw [Epoch.Plan.resetCost,hh]
theorem costs : Costs D J (r+1) (fun L => (plan D J r (p L)).fees (f L)) :=
  ⟨(h.setupCost b).plus 1000,h.wipeCost b,
    (((h.editCost b).add (h.resetCost b)).plus 1000).cast (by unfold editDegree; omega),
    (h.gainCost b).plus 1000,
    b.ask.add (((h.index.plus (Canopy.height D)).plus 1).times 4000)⟩
end Level

theorem fees (h : Level D J r p) : Costs D J r (fun L => Chain.fees D J r (p L)) := by
  induction r generalizing p with
  | zero => exact bottom h
  | succ r ih => exact h.costs (ih h.child)

theorem lossBound (h : Level D J r p) : Bound D (lossDegree r) (fun L => Chain.loss D J r (p L)) := by
  induction r generalizing p with
  | zero => exact h.edges
  | succ r ih =>
    have ht := h.treeLoss
    have hp := h.protectedLoss
    have hh := (((ht.times 2).mul (hp.bump 1)).bump 1)
    exact ((hp.add (ht.times 3)).add ((ih h.child).mul hh)).cast (by unfold lossDegree; omega)

end
end WM.Growth
