import WeightedMatching.Ruler.Numeric
namespace WM.Ruler
open Sizing Layer Finset
noncomputable section

def τ (D L N i : ℕ) : ℝ := (size L:ℝ)^5/((N:ℝ)*(root D L:ℝ)^i)

structure Limits (B : Base) (n L N : ℕ) : Prop where
  cover : B.X.card+B.E.card ≤ N
  nonempty : B.X.Nonempty
  max : N ≤ size L ^ 2
  keys : ∀ e ∈ B.E, key e < 2^digits n
  vertices : Route.Tally.Fit n B.X
  lower : ∀ e ∈ B.E, 1/(size L:ℝ)^5 ≤ e.2
  upper : ∀ e ∈ B.E, e.2 ≤ (size L:ℝ)^3

variable {D n L N i : ℕ} {B : Base} {e : Arc}
theorem Limits.pos (b : Limits B n L N) : 0 < N :=
  (card_pos.mpr b.nonempty).trans_le ((Nat.le_add_right _ _).trans b.cover)
theorem Limits.small (b : Limits B n L N) : B.E.card ≤ size L^2 :=
  (Nat.le_add_left _ _).trans (b.cover.trans b.max)
theorem Limits.total (b : Limits B n L N) :
    (∑ e ∈ B.E, e.2) ≤ (size L:ℝ)^5 := by
  apply le_trans (sum_le_sum b.upper)
  rw [sum_const,nsmul_eq_mul,show 5=2+3 by rfl,pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast b.small) (by positivity)
theorem Limits.scale (b : Limits B n L N) (D i : ℕ) : 0 < τ D L N i := by
  have := b.pos; have := size_pos L; have := root_pos D L
  unfold τ; positivity
theorem Limits.ratio (b : Limits B n L N) (h : Wide D n L) (hi : i ≤ depth D) (he : e ∈ B.E) :
    e.2/τ D L N i < (2:ℝ)^digits n := by
  have hv := size_pos L
  have hb : e.2 ≤ (size L:ℝ)^5 :=
    (b.upper _ he).trans (pow_le_pow_right₀ (by exact_mod_cast hv) (by decide))
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right hb (b.scale D i).le)
  unfold τ; rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (by positivity)]
  exact_mod_cast h.radix b.max hi

def Wide.setup (h : Wide D n L) : Route.Block.Setup :=
  ⟨law D (n,L),height D,height D,root D L,h.range.rules⟩

def model (h : Wide D n L) (b : Limits B n L N) (i : ℕ) (hi : i ≤ depth D) : Model where
  toBase := B
  a := h.setup
  k := digits n
  τ := τ D L N i
  enough := by change 8*D ≤ n; have := h.large; have := h.address; omega
  length := by change n/2+n/2 ≤ n; omega
  fit := b.keys
  scale := b.scale D i
  upper := fun _ he => b.ratio h hi he
  size := ((Nat.le_add_right _ _).trans b.cover).trans_lt (h.room b.max)

theorem budget (h : Wide D n L) (b : Limits B n L N) (hi : i ≤ depth D) :
    Budget (model h b i hi) N := by
  refine ⟨b.cover,b.pos,h.space b.max,?_⟩
  change 256*lg L*(lg L+1)*root D L ≤ pad (lg L)*root D L
  apply Nat.mul_le_mul_right
  unfold pad; ring_nf; omega

theorem next (h : Wide D n L) (b : Limits B n L N) (hi : i+1 ≤ depth D) :
    Tower.Next (model h b i (Nat.le_of_succ_le hi)) (model h b (i+1) hi) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change τ D L N (i+1)=τ D L N i/(root D L:ℝ)
  rw [τ,τ,pow_succ _ i,← mul_assoc,div_div]

end
end WM.Ruler
