import WeightedMatching.Fast.Programs

/-! The exponent accounting keeps all powers of the fixed root separate
from polynomials in L. The dynamic levels number 16. The exponent in the
work for one update is at most 2J+44, while M has exponent 16J. -/
namespace WM.Fast
open Chain
open Growth (Bound buildDegree editDegree)
noncomputable section

variable {J : ℕ}

theorem bits_bound (D : ℕ) : Bound D 0 bits :=
  (((Bound.log D).times 128).times (4^(levels+1))).plus 3

theorem unit_bound (J : ℕ) : Bound (depth J) 0 (fun L => (size J L).cost) := by
  have ht := ((bits_bound (depth J)).plus (ports J)).plus 1
  exact (((ht.times (6000*(levels+1))).product (ports J^levels+1)).plus 110).plus 1

theorem card_bound (J : ℕ) : Bound (depth J) 0 (fun L => (size J L).F.card) :=
  Bound.constant _ (Forest.colors (ports J) levels).card

theorem report_bound (J : ℕ) : Bound (depth J) 0 (fun L => (size J L).report) :=
  ((((unit_bound J).times 5).add ((bits_bound (depth J)).times 1400)).add
    ((Bound.log (depth J)).times 3000)).plus 5000

theorem price_bound (h : 1≤J) :
    Bound (depth J) (2*J+44) (fun L => (size J L).price (rate J L)) := by
  have a := cost_bounds h
  have hh := (((a.edit.plus 20).times 2).add ((a.gain.plus 20).times 4))
  exact ((report_bound J).add (((unit_bound J).mul hh).plus 800)).cast
    (by unfold editDegree levels; omega)
theorem query_bound (h : 1≤J) :
    Bound (depth J) 3 (fun L => (size J L).query (rate J L)) := by
  have hh := unit_bound J
  exact ((((hh.mul (cost_bounds h).ask).add (report_bound J)).add (hh.times 100)).plus 3000)

theorem init_bound (h : 1≤J) :
    Bound (depth J) (17*J+44) (fun L => (size J L).initial (rate J L)) := by
  have hu := unit_bound J
  have hh := (((Bound.log (depth J)).times 128).add (bits_bound (depth J))).plus 1
  have hp := pow_bound (D:=depth J) (by unfold depth levels; omega)
  exact ((hu.mul (cost_bounds h).build).add ((hu.add (hh.times 5000)).mul (hp.plus 1))).cast
    (by unfold buildDegree depth levels; omega)
theorem finish_bound (h : 1≤J) :
    Bound (depth J) (depth J) (fun L => (size J L).finish) := by
  have hp := pow_bound (D:=depth J) (by unfold depth levels; omega)
  exact ((((bits_bound (depth J)).times 151).plus 250).mul hp).plus 100 |>.cast (by omega)
theorem loop_bound (h : 1≤J) :
    Bound (depth J) (16*J+136) (fun L => (size J L).budget) := by
  have hp := pow_bound (D:=depth J) (by unfold depth levels; omega)
  have hl := ((Bound.log (depth J)).times 7).bump 1
  exact ((((((K_bound J).pow 4).times (2^15)).mul hp).mul hl).bump 1).cast
    (by unfold depth levels; omega)

theorem cost_bound (h : 1≤J) : Bound (depth J) (18*J+180) (cost J) := by
  have hi := init_bound h
  have ht := loop_bound h
  have hq := ((query_bound h).plus 40).mul ht
  have hr := (price_bound h).mul ((card_bound J).mul ht)
  exact ((((hi.add hq).add (finish_bound h)).add hr).plus 1000).cast
    (by unfold depth levels; omega)

theorem setup_bound (h : 3≤J) : Bound (depth J) (depth J) (setupFee J) := by
  have hd : 34≤depth J := by unfold depth levels; omega
  have hp := pow_bound (D:=depth J) (by omega)
  have hl := Bound.log (depth J)
  have h₁ := ((((hl.plus (J*levels)).plus 10).times 400).bump
    (230000*(depth J+1)^2)).times (levels+1)
  have h₂ := ((((hl.bump (depth J+ports J+ports J^levels)).add (K_bound J)).add hp).plus levels).plus 1
  exact (h₁.add (h₂.times 10000)).cast (by omega)

/-- A fixed choice independent of the input sizes suffices. -/
theorem compare (h : 91≤J) {f : ℕ → ℕ} (hf : Bound (depth J) (18*J+180) f) :
    ∃ H : ℕ, ∀ L : ℕ, H≤L → f L^4 ≤ (2^L)^5 :=
  hf.compare (by unfold depth levels; omega) (by unfold depth levels; omega)

end
end WM.Fast
