import WeightedMatching.Mirror.Projection

namespace WM.Mirror

variable {W : Type} [AddCommGroup W]
variable {G : Instance W} {X : Edges W} {s : Originals W} {a : Index}

theorem project_cost (hs : Saved G s) (hx : X ⊆ edges a G.edges) :
    total wt X = -(total wt (project 0 s X) + total wt (project 1 s X)) := by
  induction X with
  | nil => simp [total,project]
  | cons e X ih =>
    obtain ⟨he,hX⟩ := List.cons_subset.mp hx
    specialize ih hX
    unfold total project at *
    rcases edges_mem.mp he with ⟨f,hf,rfl⟩|⟨f,hf,rfl⟩|⟨i,_,rfl⟩
    · simp only [List.filter_cons,select,tag_fwd,decide_true,ite_true,
        Nat.zero_ne_one,decide_false,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,
        hs.fwd _ hf] at ih ⊢
      change 0-wt f + _ = _
      rw [ih]
      abel
    · simp only [List.filter_cons,select,tag_rev,decide_true,ite_true,
        Nat.one_ne_zero,decide_false,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,
        hs.rev _ hf] at ih ⊢
      change 0-wt f + _ = _
      rw [ih]
      abel
    · have hn : select (W := W) 0 (diag i) = false := by simp [select]
      have hn' : select (W := W) 1 (diag i) = false := by simp [select]
      simp only [List.filter_cons,hn,hn',Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,
        show wt (diag (W := W) i) = 0 from rfl,zero_add]
      exact ih

variable [LinearOrder W] [IsOrderedAddMonoid W]

theorem Layout.best (h : Layout G a) (hs : Saved G s) (hx : Cheapest h.graph X) :
    Best G.edges wt (project 0 s X) := by
  have hh : Matching (edges a G.edges) X := hx.1.toMatching
  obtain ⟨hl,hr⟩ := projections hs hh
  have hb (P : Edges W) (hp : Matching G.edges P) :
      total wt P + total wt P ≤ total wt (project 0 s X) + total wt (project 1 s X) := by
    have hc := hx.2 _ (h.liftPerfect hp)
    rwa [project_cost hs hh.sub,lift_cost,neg_le_neg_iff] at hc
  have he := le_of_add_le_add_right (hb _ hr)
  refine ⟨hl,fun P hp => ?_⟩
  have hg := (hb P hp).trans (add_le_add le_rfl he)
  exact le_of_not_gt (fun ht => (add_lt_add ht ht).not_ge hg)

theorem Layout.free (h : Layout G a) (hs : Saved G s) {o : Option (Edges W)}
    (ho : PerfectAnswer h.graph o) :
    Best G.edges wt (o.elim [] (fun X => project 0 s X)) := by
  cases o with
  | none => exact False.elim (ho.1.mp rfl ⟨_,h.liftPerfect (Matching.nil _)⟩)
  | some X => exact h.best hs (ho.2 X rfl)

end WM.Mirror
