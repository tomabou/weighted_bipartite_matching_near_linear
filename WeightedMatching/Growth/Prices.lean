import WeightedMatching.Growth.Repair
namespace WM.Growth
open Route Sizing
noncomputable section
variable {D : ℕ} {p : ℕ → Repair.Rule} {n : ℕ → ℕ}

namespace RuleBound
variable (h : RuleBound D p)
include h
theorem capacity (d : ℕ) : Bound D 1 (fun L => Pricing.boundH (config d (p L))) :=
  ((h.quality d).plus 1).times 4
theorem high (d : ℕ) : Bound D 1 (fun L => 2*Pricing.reachH (config d (p L))) :=
  ((h.capacity d).mul h.log).times 2
theorem charge (d g : ℕ) : Bound D 2 (fun L =>
    Transfer.price (p L).1 (Pricing.scheme (config d (p L)) (.empty,.empty) .empty [])
      (Game.complexity g (p L).1)) := by
  have hu := (h.bits.plus 1).mul ((h.high d).plus 1)
  have hx := (h.game.complexity g).add ((h.bits.plus 1).times 2000)
  have hi := (((hu.add h.bits).plus 1).times 130000).add (hx.times 2)
  exact (h.turns.plus 1).mul (hi.add ((h.bits.plus 1).times 3000))
theorem partRate (d g : ℕ) :
    Bound D 8 (fun L => Pricing.partRate (config d (p L)) g) := by
  have hf := ((((h.charge d g).times 2).add ((h.game.low g (g+2)).times 2)).add
    (h.turns.times 150)).add ((((h.bits.plus 1).times 300).mul h.turns).mul (h.high d))
  exact (hf.add ((h.bits.plus 1).times 15000)).add ((h.bits.plus 1).times 3000)
theorem static (d g j : ℕ) :
    Bound D 8 (fun L => Pricing.staticRate (config d (p L)) g d j) := by
  have hs := (((h.cost g d).times 3).add ((h.partRate d g).times 8)).add ((h.bits.plus 1).times 16000)
  exact (hs.times j).plus 1
theorem partLoss (d g : ℕ) : Bound D 1 (fun L => Pricing.partLoss (config d (p L)) g) :=
  (h.game.lowLoss (g+2)).mul (h.turns.mul (h.capacity d))
end RuleBound

variable (hn : Bound D 0 n)
include hn
theorem allowance (g : ℕ) :
    Bound D 0 (fun L => Pricing.allowance (family D (n L,L)) g) :=
  ((repair hn).partLoss (height D) g).lower.plus 1

theorem priceLoss (g j : ℕ) :
    Bound D 1 (fun L => Pricing.lossAt (family D (n L,L)) g j) := by
  induction j with
  | zero => exact (Bound.constant D 1).cast (by decide)
  | succ j ih =>
    exact (((repair hn).partLoss (height D) g).bump 1).add (ih.mul ((allowance hn g).bump 1))

theorem loss : Bound D 1 (fun L => Sizing.loss D (n L,L)) := priceLoss hn _ _
theorem time : Bound D 8 (fun L => Sizing.time D (n L,L)) := by
  have ht := (repair hn).static (height D) (height D) (layers D)
  exact (ht.add ((((Bound.log D).times 66).bump (640*D)).plus 162000)).plus 30
theorem fee : Bound D 8 (fun L => Sizing.fee D (n L,L)) := by
  have hl := Bound.log D
  have hu := (((hl.plus 1).pow 2).times 1710000).mul ((hn.add (time hn)).plus 1)
  exact ((hu.plus (200000*(D+1)^2)).add (hl.times 66)).plus 100

end
end WM.Growth
