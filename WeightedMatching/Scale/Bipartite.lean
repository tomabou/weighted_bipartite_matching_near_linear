import WeightedMatching.Scale.Iteration
import WeightedMatching.Bonus

/-!
# From the reference solver to (1) and (10)

The existence of a *common* price certificate uses the proven dual witness
of the reference solver. This avoids repeating the negative cycle argument.
It does not put the reference solution into the fast algorithm's input.
-/
namespace WM.Scale
noncomputable section

abbrev Biprice := Vec ℕ × Vec ℕ

def bipartite (G : Instance ℝ) : System (Edge ℝ) Biprice where
  edges := G.edges.toFinset
  cost := wt
  B p e := p.1 (src e) - p.2 (dst e)
  demand p := (∑ u ∈ Finset.range G.l, p.1 u) - ∑ v ∈ Finset.range G.r, p.2 v
  diff p q := ⟨(fun u => p.1 u - q.1 u, fun v => p.2 v - q.2 v), fun _ => by dsimp; ring⟩

variable {G : Instance ℝ} {M N : Edges ℝ}

theorem size_edges (G : Instance ℝ) : (bipartite G).edges.card = G.m :=
  List.toFinset_card_of_nodup G.nodup

theorem cost_sum (h : Matching G.edges M) :
    (∑ e ∈ M.toFinset, (bipartite G).cost e) = total wt M :=
  List.sum_toFinset wt h.nodup

theorem full_of_perfect (h : Perfect G M) : Full (bipartite G) M.toFinset := by
  have hm := h.toMatching
  have hl : (M.map src).toFinset = Finset.range G.l :=
    Finset.Subset.antisymm hm.left_subset (fun u hu =>
      List.mem_toFinset.mpr (h.coverL u (Finset.mem_range.mp hu)))
  have hr : (M.map dst).toFinset = Finset.range G.r :=
    Finset.Subset.antisymm hm.right_subset (fun v hv =>
      List.mem_toFinset.mpr (h.coverR v (Finset.mem_range.mp hv)))
  refine ⟨fun _ he => List.mem_toFinset.mpr (hm.sub (List.mem_toFinset.mp he)), ?_⟩
  intro p
  change (∑ e ∈ M.toFinset, (p.1 (src e) - p.2 (dst e))) =
    (∑ u ∈ Finset.range G.l, p.1 u) - ∑ v ∈ Finset.range G.r, p.2 v
  rw [Finset.sum_sub_distrib, ← hl, ← hr, List.sum_toFinset _ hm.left,
    List.sum_toFinset _ hm.right, List.sum_toFinset _ hm.nodup, List.sum_toFinset _ hm.nodup,
    List.map_map, List.map_map]
  rfl

theorem certified_of_dual (h : Perfect G M) {b : ℝ} {p : Prices ℝ}
    (hd : Dual G.edges (Algo.adjusted b) M p) :
    Certified (bipartite G) M.toFinset (fun u => b - p.a u, p.b) := by
  have hr (e : Edge ℝ) :
      (bipartite G).res (fun u => b - p.a u, p.b) e = p.slack (Algo.adjusted b) e := by
    change wt e - (b - p.a (src e) - p.b (dst e)) = _ + _ - (b - wt e)
    ring
  refine ⟨full_of_perfect h, ?_, ?_⟩
  · intro e he
    rw [hr]
    exact hd.feasible e (List.mem_toFinset.mp he)
  · intro e he
    rw [hr]
    exact hd.tight e (List.mem_toFinset.mp he)

theorem common_price (h : ∃ P, Perfect G P) :
    ∃ p : Biprice, (∃ M, Cheapest G M) ∧
      ∀ N, Cheapest G N → Certified (bipartite G) N.toFinset p := by
  obtain ⟨P,hP⟩ := h
  let b := Algo.bonus G.edges
  let M := Algo.maximize G (Algo.adjusted b)
  obtain ⟨d,hd,hz⟩ := Algo.maximize_dual G (Algo.adjusted b)
  have hb := hd.optimal hz
  have hp : Perfect G M := Algo.bonus_perfect zero_lt_one hb hP
  have ho : Cheapest G M := Algo.bonus_cheapest hb hp
  let p : Biprice := (fun u => b - d.a u, d.b)
  have hc : Certified (bipartite G) M.toFinset p := certified_of_dual hp hd
  refine ⟨p, ⟨M,ho⟩, ?_⟩
  intro N hN
  have hf := full_of_perfect hN.1
  have ht : total wt N = total wt M := le_antisymm (hN.2 M ho.1) (ho.2 N hN.1)
  refine ⟨hf, hc.nonneg, ?_⟩
  apply (Finset.sum_eq_zero_iff_of_nonneg (fun e he => hc.nonneg e (hf.sub he))).mp
  rw [hf.sum_res, ← hc.cost, cost_sum hN.1.toMatching, cost_sum hp.toMatching, ht, sub_self]

theorem matching_iteration {S : State (Edge ℝ)} {L k j m : ℕ}
    (h : ∃ P, Perfect G P) (b : Setup (bipartite G) L m k)
    (r : Reach (bipartite G) m k j S) :
    j < stopBound L m k ∧ stopBound L m k ≤ m^8 ∧
    (∀ M, Cheapest G M → M.toFinset ⊆ S.live) ∧
    (∀ q, Answer (bipartite G) k S q → q.gamma = 0 →
      ∀ N, Perfect G N → N.toFinset ⊆ S.live → Cheapest G N) := by
  obtain ⟨p,⟨M,hM⟩,hp⟩ := common_price h
  have hc := hp M hM
  refine ⟨r.bound b hc, b.stop_le, fun X hx => r.keep b (hp X hx), ?_⟩
  intro q hq hz N hn hs
  have heq := r.stop b hc hq hz (full_of_perfect hn) hs
  rw [cost_sum hn.toMatching, cost_sum hM.1.toMatching] at heq
  exact ⟨hn, fun Y hy => heq.trans_le (hM.2 Y hy)⟩

end
end WM.Scale
