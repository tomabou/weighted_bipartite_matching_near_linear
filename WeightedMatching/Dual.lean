import WeightedMatching.Problem
import Mathlib.Algebra.Order.Group.Abs

namespace WM

variable {W : Type} [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]

/-- Summing a nonnegative price over a competing matching cannot beat
the price sum over a matching covering all vertices with nonzero prices. -/
theorem price_sum_le {L R : List ℕ} (hl : L.Nodup) (hr : R.Nodup)
    (a : ℕ → W) (hn : ∀ i, 0 ≤ a i) (hz : ∀ i, i ∉ R → a i = 0) :
    (L.map a).sum ≤ (R.map a).sum := by
  rw [← List.sum_toFinset a hl, ← List.sum_toFinset a hr]
  calc
    _ ≤ ∑ i ∈ L.toFinset ∪ R.toFinset, a i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun i _ _ => hn i)
    _ = _ := (Finset.sum_subset Finset.subset_union_right (fun i _ hi =>
      hz i (fun h => hi (List.mem_toFinset.mpr h)))).symm

theorem total_mono {M : Edges W} {c d : Edge W → W} (h : ∀ e ∈ M, c e ≤ d e) :
    total c M ≤ total d M := by
  unfold total
  induction M with
  | nil => exact le_refl _
  | cons a M ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih (fun e he => h e (List.mem_cons_of_mem _ he)))

omit [LinearOrder W] [IsOrderedAddMonoid W] in
theorem total_congr {M : Edges W} {c d : Edge W → W} (h : ∀ e ∈ M, c e = d e) :
    total c M = total d M := congrArg List.sum (List.map_eq_map_iff.mpr h)

omit [LinearOrder W] [IsOrderedAddMonoid W] in
theorem total_pair (M : Edges W) (a b : ℕ → W) :
    total (fun e => a (src e) + b (dst e)) M =
      ((M.map src).map a).sum + ((M.map dst).map b).sum := by
  simp only [total, List.sum_map_add, List.map_map, Function.comp_def]

/-- This is ghost data for the proof. The algorithm stores only slacks
and the common price of the unmatched left vertices. -/
structure Prices (W : Type) where
  a : ℕ → W
  b : ℕ → W
  mu : W

variable {E M P : Edges W} {c : Edge W → W} {p : Prices W}

def Prices.slack (p : Prices W) (c : Edge W → W) (e : Edge W) :=
  p.a (src e) + p.b (dst e) - c e

/-- Dual feasibility and complementary slackness at cardinality `M.length`.
The common lower bound `mu` is also the price of every free left vertex. -/
structure Dual (E : Edges W) (c : Edge W → W) (M : Edges W) (p : Prices W) : Prop where
  matching : Matching E M
  nonneg : 0 ≤ p.mu
  left : ∀ u, p.mu ≤ p.a u
  right : ∀ v, 0 ≤ p.b v
  freeL : ∀ u, u ∉ M.map src → p.a u = p.mu
  freeR : ∀ v, v ∉ M.map dst → p.b v = 0
  feasible : ∀ e ∈ E, 0 ≤ p.slack c e
  tight : ∀ e ∈ M, p.slack c e = 0

theorem Dual.optimal (h : Dual E c M p) (hz : p.mu = 0) : Best E c M := by
  refine ⟨h.matching, fun P hP => ?_⟩
  calc
    total c P ≤ total (fun e => p.a (src e) + p.b (dst e)) P :=
      total_mono (fun e he => sub_nonneg.mp (h.feasible _ (hP.sub he)))
    _ ≤ total (fun e => p.a (src e) + p.b (dst e)) M := by
      rw [total_pair, total_pair]
      exact add_le_add
        (price_sum_le hP.left h.matching.left p.a (fun u => h.nonneg.trans (h.left u))
          (fun u hu => (h.freeL u hu).trans hz))
        (price_sum_le hP.right h.matching.right p.b h.right h.freeR)
    _ = total c M := total_congr (fun e he => sub_eq_zero.mp (h.tight e he))

theorem Dual.initial (E : Edges W) (c : Edge W → W) (mu : W) (h0 : 0 ≤ mu)
    (hub : ∀ e ∈ E, c e ≤ mu) :
    Dual E c [] ⟨fun _ => mu, fun _ => 0, mu⟩ :=
  ⟨Matching.nil E, h0, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun e he => by simpa [Prices.slack] using (sub_nonneg.mpr (hub e he)),
    fun _ he => False.elim (List.not_mem_nil he)⟩

end WM
