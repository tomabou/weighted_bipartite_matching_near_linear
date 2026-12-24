import WeightedMatching.Growth.Game
namespace WM.Growth
open Route Sizing

structure RuleBound (D : ℕ) (p : ℕ → Repair.Rule) : Prop where
  game : GameBound D (fun L => (p L).1)
  ratio : Bound D 1 (fun L => Repair.ratio (p L))
  radius : Bound D 1 (fun L => Repair.radius (p L))
  cap : Bound D 1 (fun L => Repair.cap (p L))
  mult : Bound D 0 (fun L => Repair.mult (p L))
  base : Bound D 1 (fun L => Repair.base (p L))

variable {D : ℕ} {p : ℕ → Repair.Rule} {n : ℕ → ℕ}

theorem degree (h : Bound D 0 (fun L => Repair.turns (p L)))
    (hm : Bound D 0 (fun L => Repair.mult (p L))) (d : ℕ) :
    Bound D 0 (fun L => Repair.degreeAt (p L) d) := by
  induction d with
  | zero => exact h.times 2
  | succ d ih => exact (hm.mul ih).plus 1
theorem repair (hn : Bound D 0 n) : RuleBound D (fun L => law D (n L,L)) := by
  have he := game hn
  have hr := ((((he.lg.plus 1).pow 3).times 16384).mul he.width)
  have hm := ((he.rate.times 4).times (2^height D)).times 4
  have hd := degree (p := fun L => start (height D) (env D (n L,L))) he.turns hm (height D)
  exact ⟨he,hr,(hr.times 4).mul he.lg,(hr.times 2).mul ((hm.mul hd).plus 2),hm,he.width⟩

namespace RuleBound
variable (h : RuleBound D p)
include h
theorem turns : Bound D 0 (fun L => Repair.turns (p L)) := h.game.turns
theorem bits : Bound D 0 (fun L => Repair.bitsOf (p L)) := h.game.bits
theorem log : Bound D 0 (fun L => Repair.logOf (p L)) := h.game.lg
theorem loss (d : ℕ) : Bound D 0 (fun L => Repair.lossAt (p L) d) :=
  (h.game.rate.times 4).times (2^d)
theorem demand (d : ℕ) : Bound D 0 (fun L => Repair.demandAt (p L) d) :=
  (h.mult.mul (degree h.turns h.mult d)).plus 2
theorem load (d : ℕ) : Bound D 1 (fun L => Repair.loadAt (p L) d) := (h.turns.plus d).mul h.cap
theorem quality (d : ℕ) : Bound D 1 (fun L => Repair.quality (p L) d) := (h.loss d).mul (h.load d)
theorem margin : Bound D 0 (fun L => Repair.margin (p L)) := h.mult.times 16
theorem penalty (d : ℕ) : Bound D 0 (fun L => Repair.penalty (p L) d) :=
  ((h.margin.times 16).mul (h.turns.plus 1)).mul ((h.demand d).plus 2)
theorem top (g : ℕ) : Bound D 2 (fun L => Repair.topFee (p L) g) :=
  (h.turns.plus 1).mul ((((h.bits.plus 1).times 300000).mul ((h.radius.times 2).plus 1)).add
    (((h.game.complexity g).add ((h.bits.plus 1).times 2000)).times 2))
theorem rate (g : ℕ) : Bound D 2 (fun L => Repair.rate (p L) g) :=
  ((h.top g).add ((((h.bits.plus 1).times 55000).mul ((h.radius.times 2).plus 1)).mul
    (h.base.plus 1))).plus 1
theorem bank (g d : ℕ) : Bound D 2 (fun L => Repair.bank (p L) g d) :=
  ((h.rate g).mul (h.margin.times 8)).plus (Repair.idle d+100)
theorem extra (g d : ℕ) : Bound D 2 (fun L => Panel.extra (p L) g d) :=
  (h.bank g d).mul (Bound.constant D (2^(d+1)))
theorem change (g d : ℕ) : Bound D 3 (fun L => Panel.changeFee (p L) g d) := by
  have he := (((h.bits.plus 1).times 12000).mul ((h.load d).plus 1)).mul (Bound.constant D (d+1))
  exact ((he.add ((h.extra g d).times 2)).add ((h.extra g d).mul ((h.load d).times 2))).plus 100
theorem price (g d : ℕ) : Bound D 3 (fun L => Panel.price (p L) g d) := by
  have hs := ((h.rate g).times 2).mul (h.penalty d)
  exact ((hs.add ((h.change g d).times 2)).plus (2*Repair.idle d)).plus 300
theorem addCost (g d : ℕ) : Bound D 3 (fun L => Shard.addCost (p L) g d (Repair.base (p L))) :=
  (((((h.bits.plus 1).times 3000).mul (Bound.constant D (d+1))).add
    (h.base.times 56)).add ((h.extra g d).mul h.base)).plus 150
theorem factor (g d : ℕ) : Bound D 3 (fun L => Shard.factor (p L) g d (Repair.base (p L))) :=
  (((h.price g d).times 4).add ((h.addCost g d).times 2)).add ((h.bits.plus 1).times 7000)
theorem cost (g d : ℕ) : Bound D 3 (fun L => Shard.cost (p L) g d (Repair.base (p L))) :=
  ((((h.change g d).add (((h.factor g d).times 4).mul h.log)).add
    (((h.price g d).plus 200).times 4)).plus (22*d)).plus 500

end RuleBound
end WM.Growth
