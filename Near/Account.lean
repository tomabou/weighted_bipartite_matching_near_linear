import Near.Family

/-! The top-level exponent sum includes setup, construction, replay,
all reports and final enumeration. -/
namespace WM.Near
open Growth (Bound buildDegree editDegree)
noncomputable section

theorem bits_bound (t : Plan) : Bound t.D 0 (bits t) :=
  (((Bound.log t.D).times 128).times (4^(t.H+1))).plus 3

theorem unit_bound (t : Plan) : Bound t.D 0 (fun L => (size t L).cost) := by
  have ht := ((bits_bound t).plus (ports t)).plus 1
  exact (((ht.times (6000*(t.H+1))).product (ports t^t.H+1)).plus 110).plus 1

theorem card_bound (t : Plan) : Bound t.D 0 (fun L => (size t L).F.card) :=
  Bound.constant _ (Forest.colors (ports t) t.H).card

theorem report_bound (t : Plan) : Bound t.D 0 (fun L => (size t L).report) :=
  ((((unit_bound t).times 5).add ((bits_bound t).times 1400)).add
    ((Bound.log t.D).times 3000)).plus 5000

theorem price_bound (t : Plan) :
    Bound t.D (2*t.J+12+2*t.H) (fun L => (size t L).price (rate t L)) := by
  have a := cost_bounds t
  have hh := (((a.edit.plus 20).times 2).add ((a.gain.plus 20).times 4))
  exact ((report_bound t).add (((unit_bound t).mul hh).plus 800)).cast
    (by unfold editDegree; omega)
theorem query_bound (t : Plan) :
    Bound t.D 3 (fun L => (size t L).query (rate t L)) := by
  have hh := unit_bound t
  exact ((((hh.mul (cost_bounds t).ask).add (report_bound t)).add (hh.times 100)).plus 3000)

theorem init_bound (t : Plan) :
    Bound t.D (t.D+t.J+12+2*t.H) (fun L => (size t L).initial (rate t L)) := by
  have hu := unit_bound t
  have hh := (((Bound.log t.D).times 128).add (bits_bound t)).plus 1
  have hp := Chain.pow_bound t.Dpos
  exact ((hu.mul (cost_bounds t).build).add ((hu.add (hh.times 5000)).mul (hp.plus 1))).cast
    (by unfold buildDegree Plan.D; omega)
theorem finish_bound (t : Plan) :
    Bound t.D t.D (fun L => (size t L).finish) := by
  have hp := Chain.pow_bound t.Dpos
  exact ((((bits_bound t).times 151).plus 250).mul hp).plus 100 |>.cast (by omega)
theorem loop_bound (t : Plan) :
    Bound t.D (t.D+8*t.H+8) (fun L => (size t L).budget) := by
  have hp := Chain.pow_bound t.Dpos
  have hl := ((Bound.log t.D).times 7).bump 1
  exact ((((((K_bound t).pow 4).times (2^15)).mul hp).mul hl).bump 1).cast
    (by omega)

theorem cost_bound (t : Plan) : Bound t.D t.degree (cost t) := by
  have hi := init_bound t
  have ht := loop_bound t
  have hq := ((query_bound t).plus 40).mul ht
  have hr := (price_bound t).mul ((card_bound t).mul ht)
  exact ((((hi.add hq).add (finish_bound t)).add hr).plus 1000).cast
    (by unfold Plan.degree; omega)

theorem setup_bound (t : Plan) : Bound t.D t.D (setupFee t) := by
  have := t.Hpos; have := t.large
  have hp := Chain.pow_bound t.Dpos
  have hl := Bound.log t.D
  have h₁ := ((((hl.plus (t.J*t.H)).plus 10).times 400).bump
    (230000*(t.D+1)^2)).times (t.H+1)
  have h₂ := ((((hl.bump (t.D+ports t+ports t^t.H)).add (K_bound t)).add hp).plus t.H).plus 1
  exact (h₁.add (h₂.times 10000)).cast (by omega)

end
end WM.Near
