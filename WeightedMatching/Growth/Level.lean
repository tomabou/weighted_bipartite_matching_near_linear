import WeightedMatching.Growth.Stack
namespace WM.Growth
open Chain (plan)
open Stage (Limits Fees)
noncomputable section
def sizeDegree (J r : ℕ) := J*r+1
def buildDegree (J r : ℕ) := J*r+J+12+2*r
def editDegree (J r : ℕ) := 2*J+12+2*r
def lossDegree (r : ℕ) := 2*r+1
structure Level (D J r : ℕ) (p : ℕ → Limits) : Prop where
  exact : ∀ L, (p L).k=L
  index : Bound D 0 (fun L => (p L).n)
  edges : Bound D (sizeDegree J r) (fun L => (p L).m)
structure Costs (D J r : ℕ) (f : ℕ → Fees) : Prop where
  build : Bound D (buildDegree J r) (fun L => (f L).startup)
  wipe : Bound D (sizeDegree J r) (fun L => (f L).wipe)
  edit : Bound D (editDegree J r) (fun L => (f L).edit)
  gain : Bound D r (fun L => (f L).gain)
  ask : Bound D 3 (fun L => (f L).ask)

variable {D J r : ℕ} {p : ℕ → Limits} {f : ℕ → Fees}
theorem bottom (h : Level D J 0 p) : Costs D J 0 (fun L => Stage.Bottom.fees (p L)) := by
  have hm : Bound D 1 (fun L => (p L).m) := h.edges
  exact ⟨(Bound.constant D 20).cast (by omega),(Bound.constant D 5).cast (by omega),
    ((hm.plus 1).times 120).cast (by unfold editDegree; omega),
    (h.index.plus 1).times 700,((h.index.plus 1).times 53000).mul ((hm.plus 1).pow 3)⟩

namespace Level
variable (h : Level D J (r+1) p)
include h

theorem period : Bound D (J*r) (fun L => (plan D J r (p L)).j) :=
  (Bound.rootPow D (J*r)).swap fun L => by
    simp only [plan,Chain.length,Chain.term,Chain.req,h.exact]
theorem total : Bound D (sizeDegree J (r+1)) (fun L => (plan D J r (p L)).N) :=
  (((h.edges.times 3).add h.period).plus 1).cast (by unfold sizeDegree; rw [Nat.mul_succ]; omega)
theorem baseLoss : Bound D 1 (fun L => (plan D J r (p L)).baseLoss) :=
  (Growth.loss h.index).swap fun L => by simp only [Epoch.Plan.baseLoss,plan,h.exact]
theorem exceptions : Bound D (sizeDegree J r) (fun L => (plan D J r (p L)).initialSize) := by
  have hh := maxSize h.baseLoss h.period
  refine hh.swap (g:=fun L => (plan D J r (p L)).initialSize) ?_ |>.cast ?_
  · intro L; simp only [Epoch.Plan.initialSize,show (plan D J r (p L)).k=L from h.exact L]
  · unfold sizeDegree; omega
theorem cap : Bound D (sizeDegree J r) (fun L => (plan D J r (p L)).cap) :=
  (h.exceptions.add h.period).cast (by unfold sizeDegree; omega)
theorem child : Level D J r (fun L => (plan D J r (p L)).child) :=
  ⟨h.exact,h.index.times 4,h.cap.times (2*Canopy.height D+1)⟩
theorem protectedLoss : Bound D 1 (fun L => (plan D J r (p L)).protectedLoss) :=
  (resilient h.baseLoss).swap fun L => by
    rw [Epoch.Plan.protectedLoss,show (plan D J r (p L)).k=L from h.exact L]
theorem treeLoss : Bound D 1 (fun L => (plan D J r (p L)).treeLoss) :=
  (Growth.towerLoss h.index).swap fun L => by simp only [Epoch.Plan.treeLoss,plan,h.exact]
theorem localRate : Bound D 0 (fun L => (plan D J r (p L)).localRate) :=
  ((((h.index.plus (Canopy.height D)).plus 1).pow 2).times 1000000)
theorem marks : Bound D 0 (fun L => Canopy.capacity D (p L).n (p L).k) :=
  (markAllowance h.index).swap fun L => by rw [h.exact]
theorem assembly : Bound D 1 (fun L => Canopy.assembleCost D (p L).n (p L).k) :=
  (assemble h.index).swap fun L => by rw [h.exact]
theorem launch : Bound D (4+sizeDegree J (r+1)) (fun L =>
    Canopy.launchCost D (p L).n (p L).k (plan D J r (p L)).N) :=
  (Growth.launch h.index h.total).swap fun L => by rw [h.exact]
theorem priceCost : Bound D (J*r+2*J+10) (fun L => (plan D J r (p L)).priceCost) := by
  have ha : Bound D 8 (fun L => Sizing.fee D ((p L).n,(p L).k)) :=
    (Growth.fee h.index).swap fun L => by rw [h.exact]
  refine ((ha.mul (h.total.pow 2)).divRoot J r ?_).swap ?_
  · unfold sizeDegree; rw [Nat.mul_succ J r]; omega
  · intro L
    rw [Epoch.Plan.priceCost]
    have hh : (plan D J r (p L)).j=Chain.term D J r L := by
      simp only [plan,Chain.length,Chain.req,h.exact]
    rw [hh]; rfl
end Level
end
end WM.Growth
