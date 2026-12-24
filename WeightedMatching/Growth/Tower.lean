import WeightedMatching.Ruler.Cost
import WeightedMatching.Growth.Prices

namespace WM.Growth
open Sizing
noncomputable section
variable {D : ℕ} {p : ℕ → Route.Repair.Rule} {n k : ℕ → ℕ}
namespace RuleBound
variable (a : RuleBound D p)
include a

theorem pending (d : ℕ) : Bound D 3 (fun L => Ruler.pending d (p L)) :=
  (a.price d d).add (((a.bits.plus d).plus 1).times 1000)
theorem patch (d : ℕ) : Bound D 3 (fun L => Ruler.patch d (p L)) :=
  ((a.change d d).times 4).add ((((a.factor d d).add
    ((a.pending d).add ((a.bits.plus 1).times 9000))).times 2).mul a.log)
theorem layerRate : Bound D 1 (fun L => Ruler.rate (p L)) :=
  ((a.log.plus 1).times 100).mul a.base
theorem layerStep (d : ℕ) (hk : Bound D 0 k) :
    Bound D 3 (fun L => Ruler.stepCost d (k L) (p L)) :=
  (((a.patch d).add (((a.pending d).add (a.bits.times 22)).plus 300)).add
    (((a.bits.plus d).plus 1).times 1500)).add (((a.bits.add hk).plus 1).times 14000)
theorem unitCost (d : ℕ) (hk : Bound D 0 k) :
    Bound D 4 (fun L => Ruler.unitCost d (k L) (p L)) :=
  (((((a.patch d).add (((a.bits.plus d).plus 1).times 3000)).mul a.layerRate).add
    ((a.bits.plus 1).times 2600)).add (((a.layerStep d hk).plus 300).mul a.layerRate)).plus 300

end RuleBound
variable (hn : Bound D 0 n)
include hn
theorem towerCharge : Bound D 1 (fun L => Ruler.charge D (n L,L)) :=
  ((((Bound.unit D).times 14).plus 250).times (Ruler.depth D+1)).add ((hn.plus 1).times 500)
theorem towerFee : Bound D 4 (fun L => Ruler.fee D (n L,L)) :=
  (((((repair hn).unitCost (height D) (hn.div (fun _ => 2))).times (Ruler.depth D)).add
    (towerCharge hn)).add ((hn.plus 1).times 4000)).add
    ((((Bound.log D).times 150).bump (800*D)).plus 323014)

theorem towerLossAt (j : ℕ) :
    Bound D 1 (fun L => Ruler.lossAt (family D (n L,L)) j) := by
  have hq : Bound D 1 (fun L => (family D (n L,L)).2.2) :=
    ((repair hn).quality (height D)).plus 1
  have hf : Bound D 0 (fun L => Ruler.factor (family D (n L,L))) :=
    hq.lower.plus 2
  induction j with
  | zero => exact (Bound.constant D 0).cast (by decide)
  | succ j ih => exact hq.add (ih.mul hf)

theorem towerLoss : Bound D 1 (fun L => Ruler.loss D (n L,L)) := towerLossAt hn _
end
end WM.Growth
