import WeightedMatching.Pricing.UnitTime

/-! Lemmas C and A, for any costed parameter constructor satisfying
the numerical sizing conditions. No pricing or graph oracle is assumed. -/
namespace WM.Pricing
open Machine Machine.Code Trie
noncomputable section

abbrev Family := (ℕ × ℕ) → Config
def unit (F : Family) (g d j : ℕ) : Protect.UnitPrice :=
  fun a => static g d j (F (a.1,a.2.1),a.2.2.2)
def rate (c : Config) (g d j r : ℕ) := staticRate c g d j+r+30
structure Sized (c : Config) (n L g d B j : ℕ) : Prop extends Setup c g d B where
  bits : widthH c = n
  log : 8*(2^L)^5 < 2^Route.Repair.logOf (rule c)
  layers : (2^L)^5 < B^j

variable {F : Family} {f : Code ℝ F} {n L g d B j r : ℕ} {c : Config}

def P.unit (f : Code ℝ F) (g d j : ℕ) : Code ℝ (Pricing.unit F g d j) :=
  ((((arg.fst.pair arg.snd.fst).seq f).pair arg.snd.snd.snd)).seq (P.static g d j)

theorem loss_pos (c : Config) (g j : ℕ) : 0 < lossAt c g j := by
  cases j <;> simp only [lossAt,stepLoss] <;> omega

theorem Sized.input (h : Sized c n L g d B j) {w : List ℕ} {l : Arcs}
    (hw : Trie.Fits n w) (hl : Protect.Inside w l) (hs : w.length+l.length ≤ (2^L)^5) :
    Input c l := by
  have ha : 2^Route.Repair.logOf (rule c) ≤ 2^widthH c :=
    (Nat.le_mul_of_pos_left _ (Route.Game.rounds_pos _)).trans h.params.game.space
  refine ⟨?_,?_,(Nat.mul_le_mul_left 8 ((Nat.le_add_left _ _).trans hs)).trans_lt h.log⟩
  · rw [h.bits]; exact fun _ he => ⟨hw _ (hl _ he).1,hw _ (hl _ he).2⟩
  · have := h.log; omega

/-- Lemma C includes the cost of constructing the parameters anew. -/
theorem unit_price (h : Sized (F (n,L)) n L g d B j) (hf : f.time (n,L) ≤ r) :
    Protect.UnitBound (P.unit f g d j) n L (lossAt (F (n,L)) g j) (rate (F (n,L)) g d j r) := by
  constructor
  intro w l _ hw hl hs
  have ha := h.input hw hl hs
  have hb := h.correct ha (((Nat.le_add_left _ _).trans hs).trans_lt h.layers)
  rw [h.bits] at hb
  refine ⟨fun y t ht => hb y t ht.le,?_⟩
  have := static_time ha h.toTuned j
  unfold P.unit rate; scalar_time; ring_nf at *; omega

end
end WM.Pricing
