import WeightedMatching.Tight.Search
namespace WM.Tight
open Scale Machine Algo
noncomputable section
variable {G : Instance ℝ} {M : Edges ℝ} {q : Biprice} {s : Stage ℝ}

theorem reduced (hm : Perfect G M) (hq : Certified (bipartite G) M.toFinset q) :
    Reduced G (G.edges.filter (fun e => decide ((bipartite G).res q e≤0))) := by
  refine ⟨List.filter_sublist,?_,?_⟩
  · intro N hn e he
    have hh := full_of_perfect hn.1
    have hsum : (∑ f ∈ N.toFinset, (bipartite G).res q f) ≤ 0 := by
      rw [hh.sum_res,← hq.cost,cost_sum hn.1.toMatching,cost_sum hm.toMatching,sub_nonpos]
      exact hn.2 M hm
    have ht := Finset.single_le_sum (f:=(bipartite G).res q)
      (fun f hf => hq.nonneg f (hh.sub hf)) (List.mem_toFinset.mpr he)
    exact List.mem_filter.mpr ⟨hn.1.sub he,decide_eq_true (ht.trans hsum)⟩
  · intro N hn hs
    have hh : Certified (bipartite G) N.toFinset q := by
      refine ⟨full_of_perfect hn,hq.nonneg,fun e he => ?_⟩
      have he' := List.mem_toFinset.mp he
      exact le_antisymm (of_decide_eq_true (List.mem_filter.mp (hs he')).2)
        (hq.nonneg e (List.mem_toFinset.mpr (hn.sub he')))
    refine ⟨hn,fun T ht => ?_⟩
    rw [← cost_sum hn.toMatching,← cost_sum ht.toMatching]; exact hh.optimal (full_of_perfect ht)

theorem filter_correct (hs : Ready G.edges (score G.edges) s) (hp : Perfect G s.2) :
    Reduced G (tight s) := by
  obtain ⟨p,F,hd,he⟩ := hs
  rw [tight_eq _ _ _ _ _ he]
  have hc := certified_of_dual (b:=bonus G.edges) hp hd
  let q : Biprice := (fun i => bonus G.edges - p.a i,p.b)
  have hv : p.slack (score G.edges)=(bipartite G).res q := by
    funext e
    change p.a (src e)+p.b (dst e)-(bonus G.edges-wt e)=
      wt e-(bonus G.edges-p.a (src e)-p.b (dst e))
    ring
  rw [hv]; exact reduced hp hc

theorem completed (hp : Perfect G M) :
    ∃ t, iterate (Algo.round (G.cap+1)) (G.cap+1-1) (prepare G.edges)=.inl t ∧
      Ready G.edges (score G.edges) t ∧ Perfect G t.2 :=
  augment zero_lt_one hp (seed_ready _ _) (by simp [prepare,seed])

theorem correct (hp : Perfect G M) : Reduced G (reduce G.input) := by
  obtain ⟨t,he,ht,hp'⟩ := completed hp
  change Reduced G (search (G.cap+1) (prepare G.edges))
  rw [search,he]; exact filter_correct ht hp'
end
end WM.Tight
