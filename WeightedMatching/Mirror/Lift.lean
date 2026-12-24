import WeightedMatching.Mirror.Graph

/-! Any original matching extends to a perfect matching on the doubled
instance. This construction is only used for competitors in the proof. -/
namespace WM.Mirror
variable {W : Type} [AddCommGroup W]
variable {G : Instance W} {a : Index} {M : Edges W}

def outside (a : Index) (M : Edges W) : List ℕ :=
  (List.range a.1).filter (fun i => !(decide (i ∈ M.map (L a) ++ M.map (R a))))

def lift (a : Index) (M : Edges W) : Edges W :=
  M.map (forward a) ++ M.map (reverse a) ++ (outside a M).map diag

omit [AddCommGroup W] in
theorem mem_outside {i : ℕ} : i ∈ outside a M ↔
    i < a.1 ∧ i ∉ M.map (L a) ∧ i ∉ M.map (R a) := by
  simp [outside]

theorem src_lift (a : Index) (M : Edges W) :
    (lift a M).map src = M.map (L a) ++ M.map (R a) ++ outside a M := by
  rw [lift,List.map_append,List.map_append,List.map_map,List.map_map,List.map_map,
    show src ∘ diag (W := W) = id from rfl,List.map_id]
  rfl

theorem dst_lift (a : Index) (M : Edges W) :
    (lift a M).map dst = M.map (R a) ++ M.map (L a) ++ outside a M := by
  rw [lift,List.map_append,List.map_append,List.map_map,List.map_map,List.map_map,
    show dst ∘ diag (W := W) = id from rfl,List.map_id]
  rfl

theorem Layout.liftPerfect (h : Layout G a) (hm : Matching G.edges M) :
    Perfect h.graph (lift a M) := by
  have hL : (M.map (L a)).Nodup :=
    hm.nodup.map_on (fun _ he _ hf hh => hm.src_unique he hf (h.uniqueL _ (hm.sub he) _ (hm.sub hf) hh))
  have hR : (M.map (R a)).Nodup :=
    hm.nodup.map_on (fun _ he _ hf hh => hm.dst_unique he hf (h.uniqueR _ (hm.sub he) _ (hm.sub hf) hh))
  have hLR : (M.map (L a)).Disjoint (M.map (R a)) := by
    intro i hi hj
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    obtain ⟨f,hf,heq⟩ := List.mem_map.mp hj
    exact h.apart _ (hm.sub he) _ (hm.sub hf) heq.symm
  have hd : (outside a M).Nodup := List.nodup_range.filter _
  have hdL : (M.map (L a)).Disjoint (outside a M) :=
    fun _ hi hj => (mem_outside.mp hj).2.1 hi
  have hdR : (M.map (R a)).Disjoint (outside a M) :=
    fun _ hi hj => (mem_outside.mp hj).2.2 hi
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro e he
    apply edges_mem.mpr
    simp only [lift,List.mem_append,List.mem_map,or_assoc] at he
    rcases he with ⟨f,hf,rfl⟩|⟨f,hf,rfl⟩|⟨i,hi,rfl⟩
    · exact Or.inl ⟨f,hm.sub hf,rfl⟩
    · exact Or.inr (Or.inl ⟨f,hm.sub hf,rfl⟩)
    · exact Or.inr (Or.inr ⟨i,(mem_outside.mp hi).1,rfl⟩)
  · rw [src_lift]
    exact (hL.append hR hLR).append hd (List.disjoint_append_left.mpr ⟨hdL,hdR⟩)
  · rw [dst_lift]
    exact (hR.append hL hLR.symm).append hd (List.disjoint_append_left.mpr ⟨hdR,hdL⟩)
  · intro i hi
    simp only [src_lift,List.mem_append,mem_outside]
    exact or_iff_not_imp_left.mpr (fun hn => ⟨hi,not_or.mp hn⟩)
  · intro i hi
    simp only [dst_lift,List.mem_append,mem_outside]
    apply or_iff_not_imp_left.mpr
    exact fun hn => ⟨hi,(not_or.mp hn).2,(not_or.mp hn).1⟩

theorem lift_cost (a : Index) (M : Edges W) :
    total wt (lift a M) = -(total wt M + total wt M) := by
  have hs (l : Edges W) : (l.map fun e => 0-wt e).sum = -total wt l := by
    induction l with
    | nil => simp [total]
    | cons e l ih =>
      unfold total at *
      simp only [zero_sub] at ih
      simp only [List.map_cons,List.sum_cons,ih,zero_sub,neg_add]
  have hd (l : List ℕ) : (l.map (fun _ => (0 : W))).sum = 0 := by
    induction l <;> simp_all
  simp only [lift,total,List.map_append,List.sum_append,List.map_map]
  change (M.map (fun e => 0-wt e)).sum + (M.map (fun e => 0-wt e)).sum +
    ((outside a M).map (fun _ => (0:W))).sum = -(total wt M + total wt M)
  rw [hs,hd,add_zero,neg_add]

end WM.Mirror
