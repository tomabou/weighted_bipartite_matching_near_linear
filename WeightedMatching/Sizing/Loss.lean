import WeightedMatching.Sizing.Code
namespace WM.Sizing
open Machine Machine.Code Route
noncomputable section

def loss (D : ℕ) (a : Size) := Pricing.lossAt (family D a) (height D) (layers D)
def time (D : ℕ) (a : Size) :=
  Pricing.rate (family D a) (height D) (height D) (layers D) (640*D+66*a.2+162000)
namespace P
def scale : Code ℝ Pricing.scale := (nat 4).binary arg.snd.snd .mulI
def crowd : Code ℝ Pricing.crowd :=
  ((((nat 16).binary Pricing.P.slope .mulI).binary
    (Pricing.P.depth.binary Pricing.P.depth .plusI) .mulI).binary
      (atom .oneI) .plusI).binary arg.fst.snd .mulI
def load : Code ℝ Pricing.loadBound := Game.P.rounds.binary crowd .mulI
def combine : Code ℝ (fun a : Game.Env × ℕ => Pricing.combined a.1 a.2) :=
  let c := arg.snd.binary (arg.fst.seq load) .mulI
  c.binary (((nat 8).binary (arg.fst.seq scale) .mulI).binary
    ((atom .oneI).binary ((arg.fst.seq Game.P.rounds).binary c .mulI) .plusI) .mulI) .plusI
def lowLoss : (j : ℕ) → Code ℝ (fun x => Pricing.lowLoss x j)
  | 0 => (nat 8).binary scale .mulI
  | j+1 => (lowLoss j).extend combine
def partLoss (g : ℕ) : Code ℝ (fun c => Pricing.partLoss c g) :=
  let x := arg.snd.fst.fst
  (x.seq (lowLoss (g+2))).binary
    ((x.seq Game.P.rounds).binary ((nat 4).binary arg.snd.snd .mulI) .mulI) .mulI
def stepLoss (g : ℕ) : Code ℝ (fun a : Pricing.Config × ℕ => Pricing.stepLoss a.1 g a.2) :=
  let z := arg.fst.seq (partLoss g)
  let u := (z.binary arg.fst.fst .divI).binary (atom .oneI) .plusI
  ((atom .oneI).binary z .plusI).binary
    (arg.snd.binary ((atom .oneI).binary u .plusI) .mulI) .plusI
def lossAt (g : ℕ) : (j : ℕ) → Code ℝ (fun c => Pricing.lossAt c g j)
  | 0 => atom .oneI
  | j+1 => (lossAt g j).extend (stepLoss g)
def loss (D : ℕ) : Code ℝ (Sizing.loss D) :=
  (family D).seq (lossAt (height D) (layers D))
def unit (D : ℕ) :=
  Pricing.P.unit (family D) (height D) (height D) (layers D)

theorem load_time (x : Game.Env) : load.time x ≤ 1000 := by
  have := Game.P.rounds_time x
  unfold load crowd Pricing.P.depth Pricing.P.slope
  scalar_time; simp only [nat_time]; omega
theorem combine_time (x : Game.Env) (i : ℕ) : combine.time (x,i) ≤ 2300 := by
  have := Game.P.rounds_time x
  have := load_time x
  unfold combine scale; scalar_time; simp only [nat_time]; omega
theorem lowLoss_time (x : Game.Env) (j : ℕ) : (lowLoss j).time x ≤ 2310*j+80 := by
  induction j with
  | zero => rw [lowLoss]; unfold scale; scalar_time; simp only [nat_time]; decide
  | succ j ih =>
    have := combine_time x (Pricing.lowLoss x j)
    rw [lowLoss]; scalar_time; omega
theorem partLoss_time (g : ℕ) (c : Pricing.Config) :
    (partLoss g).time c ≤ 2310*g+4900 := by
  have := lowLoss_time c.2.1.1 (g+2)
  have := Game.P.rounds_time c.2.1.1
  unfold partLoss; scalar_time; rw [nat_time]; omega
theorem stepLoss_time (g : ℕ) (c : Pricing.Config) (i : ℕ) :
    (stepLoss g).time (c,i) ≤ 4620*g+9850 := by
  have := partLoss_time g c
  unfold stepLoss; scalar_time; omega
theorem lossAt_time (g j : ℕ) (c : Pricing.Config) :
    (lossAt g j).time c ≤ (4620*g+9860)*j+1 := by
  induction j with
  | zero => simp [lossAt,time_atom,WM.Machine.Op.steps]
  | succ j ih =>
    have := stepLoss_time g c (Pricing.lossAt c g j)
    rw [lossAt]; scalar_time; rw [Nat.mul_succ]; omega
theorem loss_time (D : ℕ) (a : Size) :
    (loss D).time a ≤ 200000*(D+1)^2+66*a.2 := by
  have := family_time D a
  have := lossAt_time (height D) (layers D) (Sizing.family D a)
  rw [loss,time_seq]; unfold height layers at *; ring_nf at *; omega
end P

theorem unit_price {D n L : ℕ} (h : Range D (n,L)) (hl : 2 ≤ L) :
    Protect.UnitBound (P.unit D) n L (loss D (n,L)) (time D (n,L)) :=
  Pricing.unit_price (h.sized hl) (P.family_time D (n,L))

theorem loss_pos (D : ℕ) (a : Size) : 0 < loss D a := Pricing.loss_pos _ _ _
end
end WM.Sizing
