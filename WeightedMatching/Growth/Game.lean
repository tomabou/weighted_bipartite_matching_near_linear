import WeightedMatching.Growth.Basic
namespace WM.Growth
open Route Sizing

structure GameBound (D : ℕ) (x : ℕ → Game.Env) : Prop where
  bits : Bound D 0 (fun L => Game.bits (x L))
  lg : Bound D 0 (fun L => Game.lg (x L))
  width : Bound D 1 (fun L => Game.width (x L))
  groups : Bound D 0 (fun L => Game.groups (x L))
  rate : Bound D 0 (fun L => Game.rate (x L))

variable {D : ℕ} {x : ℕ → Game.Env} {n : ℕ → ℕ}
theorem rounds {x : ℕ → Game.Env} (h : Bound D 0 (fun L => Game.lg (x L))) :
    Bound D 0 (fun L => Game.rounds (x L)) := (h.times 21).plus 1
theorem radius (h : Bound D 0 (fun L => Game.lg (x L))) :
    Bound D 0 (fun L => Game.radius (x L)) := ((rounds h).times 3200).mul h
theorem load (h : Bound D 0 (fun L => Game.lg (x L))) :
    Bound D 0 (fun L => Game.load (x L)) := (((radius h).times (32*100)).plus 1).mul h
theorem jump (h : Bound D 0 (fun L => Game.lg (x L))) :
    Bound D 0 (fun L => Game.jump (x L)) := ((rounds h).times 16).mul (load h)

theorem game (hn : Bound D 0 n) : GameBound D (fun L => env D (n L,L)) := by
  have h := Bound.log D
  refine ⟨hn,h.times 8,Bound.unit D,(h.div (fun _ => D)).bump 5,?_⟩
  have hu : Bound D 0 (fun L => Game.lg (first D (n L,L))) := h.times 8
  simpa only [zero_mul] using (jump hu).pow (height D+1)

namespace GameBound
variable (h : GameBound D x)
include h

theorem down : GameBound D (fun L => Game.child (x L)) :=
  ⟨h.bits,h.lg,h.width,h.groups,h.rate.div (fun L => Game.jump (x L))⟩
theorem turns : Bound D 0 (fun L => Game.rounds (x L)) := rounds h.lg

theorem find {c : ℕ → ℕ} (hc : Bound D 2 c) :
    Bound D 2 (fun L => Game.findPrice (x L) (c L)) := by
  have ha := (h.rate.times 1000).mul h.turns
  have ho := (((((h.bits.plus 1).times 141000).mul ((radius h.lg).plus 1)).mul
    (h.turns.plus 1)).mul ((h.width.pow 2).plus 1)).mul ((load h.lg).plus 1)
  have hu := ((h.turns.plus 1).times 100).mul ((ho.add hc).add ((h.bits.plus 1).times 10000))
  exact (ha.plus 1).mul (hu.add ((h.bits.plus 1).times 100000))

theorem complexity (g : ℕ) : Bound D 2 (fun L => Game.complexity g (x L)) := by
  induction g generalizing x with
  | zero => exact h.find ((Bound.constant D 0).cast (by decide))
  | succ g ih => exact h.find (ih h.down)

theorem scale : Bound D 0 (fun L => Pricing.scale (x L)) := h.rate.times 4
theorem slope : Bound D 0 (fun L => Pricing.slope (x L)) := h.scale.plus 1
theorem depth : Bound D 0 (fun L => Pricing.depth (x L)) :=
  (((h.slope.times 8).times 4).mul h.turns).mul h.lg
theorem crowd : Bound D 0 (fun L => Pricing.crowd (x L)) :=
  (((h.slope.times 16).mul (h.depth.add h.depth)).plus 1).mul h.lg
theorem lowLoss (d : ℕ) : Bound D 0 (fun L => Pricing.lowLoss (x L) d) := by
  induction d with
  | zero => exact h.scale.times 8
  | succ d ih =>
    have hh := ih.mul (h.turns.mul h.crowd)
    exact hh.add ((h.scale.times 8).mul ((h.turns.mul hh).bump 1))

theorem event (g : ℕ) : Bound D 3 (fun L => Pricing.eventRate (x L) g) := by
  have h1 := (((((h.bits.plus 1).mul (h.depth.plus 1)).mul (h.turns.plus 2)).mul
    (h.width.plus 1)).times 141000).mul (h.crowd.plus 1)
  have h2 := ((h.complexity g).add ((h.bits.plus 1).times 6000)).mul (h.width.plus 2)
  exact (h.turns.plus 1).mul ((h1.add h2).plus 1000)
theorem play (g d : ℕ) : Bound D 3 (fun L => Pricing.playRate (x L) g d) :=
  ((h.event g).add (((((h.width.add h.groups).plus d).add h.turns).plus 1).times 1000)).plus 1000
theorem walk : Bound D 0 (fun L => Pricing.walkRate (x L)) :=
  ((h.turns.times 150).add ((((h.bits.plus 1).times 300).mul (h.depth.add h.depth)).mul h.turns)).plus 150
theorem join : Bound D 8 (fun L => Pricing.joinRate (x L)) :=
  (((h.bits.plus 1).times 6000).mul (h.turns.plus 2)).add
    ((((h.bits.plus 1).pow 2).times 100000).mul (((h.width.pow 2).plus 1).pow 4))
theorem low (g d : ℕ) : Bound D 8 (fun L => Pricing.lowRate (x L) g d) := by
  induction d with
  | zero =>
    exact ((((h.bits.plus 1).pow 2).times 70000000).add
      (((h.bits.plus 1).times 4000).mul (h.turns.plus 2))).cast (by decide)
  | succ d ih =>
    exact ((((h.play g d).add h.walk).add h.join).add ih).add
      (((h.bits.plus 1).times 2000).mul ((h.turns.add h.width).plus 2))

end GameBound
end WM.Growth
