import WeightedMatching.Pricing.Unit
namespace WM.Pricing
open Scale Expansion Trie Finset Route
open Route.Cut (induced degree)
open Route.Shard (Piece Pile points verts full)
noncomputable section
def baseline (g : ℕ) (c : Config) (l : Arcs) (u : Pile) :=
  quoteAt (widthH c) (info g c l u)
def groupOf (g : ℕ) (c : Config) (l : Arcs) (u : Pile) :=
  tag (widthH c) (info g c l u)
def paid (J : Route.Edges) (θ : ℕ) (v : Vec ℕ) (a : Piece) :=
  ∑ i ∈ verts a, (full J (verts a) θ i:ℝ)*v i
def allowance (c : Config) (g : ℕ) := partLoss c g / factor c + 1
def stepLoss (c : Config) (g A : ℕ) := 1 + partLoss c g + A*(1+allowance c g)

variable {c : Config} {g d : ℕ} {l : Arcs} {u : Pile} {a : Piece} {t : ℝ}

theorem paid_eq (c : Config) (g : ℕ) (l : Arcs) (u : Pile)
    (h : Cover (widthH c) (used (widthH c) l) u points) (ha : a ∈ u)
    (y z : Vec ℕ) (t : ℝ) :
    paid (field l) (factor c) (fun v => rho t (mismatch (baseline g c l u) y (groupOf g c l u) z v)) a =
      weightError (verts a) (full (field l) (verts a) (factor c)) t
        (price (widthH c) (partPrice g c (costs (widthH c) l) a)) y (-z (label (points a))) := by
  unfold paid weightError
  refine sum_congr rfl fun v hv => ?_
  dsimp only
  rw [mismatch,baseline,groupOf,info,h.eq_price _ ha (List.mem_toFinset.mp hv),
    h.eq_tag _ ha (List.mem_toFinset.mp hv),sub_neg_eq_add]

namespace Session
variable (h : Session c g d l u)
include h

theorem piece (ha : a ∈ u) (y : Vec ℕ) (ht : 0 ≤ t) :
    ∃ s, weightError (verts a) (full (field l) (verts a) (factor c)) t
        (price (widthH c) (partPrice g c (costs (widthH c) l) a)) y (-s) ≤
      (partLoss c g:ℝ)*residual (widthH c) (costs (widthH c) l)
        (induced (field l) (verts a)) t y := by
  obtain ⟨V,m,hr,he⟩ := h.stable ha
  obtain ⟨s,hs⟩ := h.tuned.accurate hr he (costs (widthH c) l) y t ht
  refine ⟨-s,?_⟩
  rw [hr.points.2,neg_neg]
  exact le_trans (sum_le_sum fun v hv => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hr.cover v hv)) (rho_nonneg ht _)) hs

theorem payment (y : Vec ℕ) (ht : 0 ≤ t) :
    ∃ z, (u.map (paid (field l) (factor c)
      (fun v => rho t (mismatch (baseline g c l u) y (groupOf g c l u) z v)))).sum ≤
      (partLoss c g:ℝ)*score l t y := by
  obtain ⟨z,hz⟩ := h.cover.shifts (fun a s =>
    weightError (verts a) (full (field l) (verts a) (factor c)) t
        (price (widthH c) (partPrice g c (costs (widthH c) l) a)) y (-s) ≤
      (partLoss c g:ℝ)*residual (widthH c) (costs (widthH c) l)
        (induced (field l) (verts a)) t y) (fun _ ha => h.piece ha y ht)
  refine ⟨z,?_⟩
  rw [← residual_eq h.input.length.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (residual_le _ _ (internal_sub _ (groupOf g c l u)) ht _) (Nat.cast_nonneg _))
  rw [residual,groupOf,info,← show field l = Game.graph (links l) from rfl,h.cover.edge_sum h.closed,← List.sum_map_mul_left]
  exact List.sum_le_sum fun _ ha => (paid_eq c g l u h.cover ha y z t).le.trans (hz _ ha)

theorem charge (v : Vec ℕ) (hv : ∀ i, 0 ≤ v i) :
    endpoints (field l) v + (factor c:ℝ)*endpoints (outside (field l) (groupOf g c l u)) v ≤
      (u.map (paid (field l) (factor c) v)).sum := by
  have hh : Cut.Closed (used (widthH c) l).toFinset (outside (field l) (groupOf g c l u)) :=
    fun _ he => h.closed _ (mem_filter.mp he).1
  rw [ends_eq h.closed,ends_eq hh,mul_sum,← sum_add_distrib,h.cover.sum]
  refine List.sum_le_sum fun a ha => sum_le_sum fun i _ => ?_
  have hb : degree (outside (field l) (groupOf g c l u)) i ≤ Shard.external (field l) (verts a) i :=
    h.cover.outgoing _ ha i
  rw [← mul_assoc,← add_mul,full,Nat.cast_add,Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right _ (hv _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (Nat.cast_nonneg _))

theorem pay (y : Vec ℕ) (ht : 0 ≤ t) :
    let r := groupOf g c l u
    let p := baseline g c l u
    ∃ z, let v := fun i => rho t (mismatch p y r z i)
         endpoints (field l) v ≤ (partLoss c g:ℝ)*score l t y ∧
         endpoints (outside (field l) r) v ≤ (allowance c g:ℝ)*score l t y := by
  obtain ⟨z,hz⟩ := h.payment y ht
  let v := fun i => rho t (mismatch (baseline g c l u) y (groupOf g c l u) z i)
  have hv i : 0 ≤ v i := rho_nonneg ht _
  have hh := (h.charge v hv).trans hz
  have hn (J : Route.Edges) : 0 ≤ endpoints J v := sum_nonneg fun _ _ => add_nonneg (hv _) (hv _)
  have hp : 0 < (factor c:ℝ) := Nat.cast_pos.mpr h.tuned.params.factor
  refine ⟨z,(le_add_of_nonneg_right (mul_nonneg hp.le (hn _))).trans hh,?_⟩
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc]
  have hb : partLoss c g ≤ factor c * allowance c g := by
    unfold allowance
    rw [mul_comm]; exact ((Nat.div_lt_iff_lt_mul h.tuned.params.factor).mp (Nat.lt_succ_self _)).le
  exact ((le_add_of_nonneg_left (hn _)).trans hh).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hb) (score_nn _ ht _))

end Session
end
end WM.Pricing
