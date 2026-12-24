import WeightedMatching.Robust.Changes
import WeightedMatching.Robust.Chain

namespace WM.Robust.Events
open Scale Lift Expansion
noncomputable section
variable {ι V : Type}

def row (G : Net ι V) (u : Vec ι) (t : ℝ) (p f y : Vec V) (e : ι) : Row :=
  let m := fun v => mark (2*t) (p v-f v) (y v)
  (Robust.slope (u e) t,G.res (f+y) e,m (G.D.tail e),m (G.D.head e))

def shift (n : ℕ) (l : List ι) (G : Net ι V) (u : Vec ι) (t : ℝ) (p f y : Vec V) :=
  choose n (2*t) (l.map (row G u t p f y))

variable {G : Net ι V} {X : Finset V} {p f y : Vec V} {u : Vec ι} {t : ℝ} {l : List ι} {n : ℕ}

theorem residual (e : ι) (ξ : ℝ) :
    changed (2*t) (row G u t p f y e) ξ = G.res (rounded (2*t) p f y ξ) e := by
  simp only [changed,row,rounded,Net.res,Tree.Ends.B,snap,Pi.add_apply]
  split_ifs <;> ring

variable [DecidableEq ι]

theorem balance (hl : l.Nodup) (he : l.toFinset = G.E) {ξ : ℝ} (hz : ξ < 2*t) :
    amount (total (2*t) (l.map (row G u t p f y))) ξ =
      stage G u t (rounded (2*t) p f y ξ) - stage G u t (f+y) := by
  rw [total_amount hz,List.map_map,stage,stage,finishCost,finishCost,← he,← Finset.sum_sub_distrib,
    List.sum_toFinset _ hl]
  simp only [Function.comp_def,residual]
  rfl

theorem values (hl : l.Nodup) (he : l.toFinset = G.E)
    (hn : 2*l.length ≤ 2^n) (hc : Closed G X) (g : Grid X (2*t) p f y) (u : Vec ι) :
    let ξ := shift n l G u t p f y
    0 ≤ ξ ∧ ξ < 2*t ∧ ∀ z, 0 ≤ z → z < 2*t →
      stage G u t (rounded (2*t) p f y ξ) ≤ stage G u t (rounded (2*t) p f y z) := by
  have h := choose_le (xs := l.map (row G u t p f y)) (by rwa [List.length_map]) g.pos (by
    intro a ha
    obtain ⟨e,he',rfl⟩ := List.mem_map.mp ha
    obtain ⟨hx,hy⟩ := hc e (he ▸ List.mem_toFinset.mpr he')
    exact ⟨(g.aligned _ hx).pos.le,(g.aligned _ hy).pos.le⟩)
  refine ⟨h.1,h.2.1,fun z hz hz' => ?_⟩
  have hb := h.2.2 z hz
  rw [balance hl he h.2.1,balance hl he hz',sub_le_sub_iff_right] at hb
  exact hb

end
end WM.Robust.Events
