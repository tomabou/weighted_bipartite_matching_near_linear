import WeightedMatching.Forest

/-! Tight-edge extension and augmentation. No path decomposition oracle is needed. -/
namespace WM
variable {W : Type} [AddCommGroup W] [LinearOrder W]
variable {E M P : Edges W} {e m : Edge W} {p : Prices W} {c : Edge W → W} {F : Forest W}

omit [LinearOrder W] in
/-- At an unreached right vertex, the old matching and every stored
alternative still agree. Toggling one more pair leaves the mate's left
endpoint free. -/
theorem Alternative.swap (a : Alternative E c M p F (src e) P)
    (he : e ∈ E) (ht : p.slack c e = 0) (hb : F.boundary e)
    (hm : m ∈ M) (hd : dst m = dst e) :
    Alternative E c M p (F.grow m (e :: removeAt P (dst e))) (src m)
      (e :: removeAt P (dst e)) := by
  have hv : dst m ∉ F.seen := hd.symm ▸ hb.2
  have hmp := a.outside m hm hv
  have hne : src m ≠ src e := by
    intro hx
    exact a.free (hx ▸ src_mem hmp)
  have hc : Matching E (e :: removeAt P (dst e)) := by
    refine (a.matching.filter _).cons he ?_ (free_removeAt _ _)
    intro hs
    obtain ⟨f,hf,eq⟩ := List.mem_map.mp hs
    exact a.free (List.mem_map.mpr ⟨f, (List.mem_filter.mp hf).1, eq⟩)
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.mem_cons, hne, false_or]
    intro hs
    obtain ⟨f,hf,eq⟩ := List.mem_map.mp hs
    obtain ⟨hf,hv'⟩ := mem_removeAt.mp hf
    exact hv' ((congrArg dst (a.matching.src_unique hf hmp eq)).trans hd)
  · intro v
    rw [← a.support, List.map_cons, List.mem_cons]
    constructor
    · rintro (rfl | hv')
      · exact hd ▸ dst_mem hmp
      · obtain ⟨f,hf,eq⟩ := List.mem_map.mp hv'
        exact List.mem_map.mpr ⟨f, (mem_removeAt.mp hf).1, eq⟩
    · intro hv'
      by_cases eq : v = dst e
      · exact Or.inl eq
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hv'
        exact Or.inr (dst_mem (mem_removeAt.mpr ⟨hf,eq⟩))
  · intro f hf hnew
    simp only [Forest.grow, Finset.mem_insert, not_or] at hnew
    exact List.mem_cons_of_mem _ (mem_removeAt.mpr
      ⟨a.outside _ hf hnew.2, fun heq => hnew.1 (heq.trans hd.symm)⟩)
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact iff_of_true (Forest.marked_grow.mpr (Or.inr hb.1))
        (Finset.mem_insert.mpr (Or.inl hd.symm))
    · have hf' := (mem_removeAt.mp hf).1
      exact Forest.balanced_grow a.matching hmp hf' (a.balanced f hf')
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ht
    · exact a.tight _ (mem_removeAt.mp hf).1
  · intro z hz hzm
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    have hfree : z ∉ P.map src := by
      intro hx
      obtain ⟨f,hf,hz'⟩ := List.mem_map.mp hx
      by_cases hfe : dst f = dst e
      · have hfm := a.matching.dst_unique hf hmp (hfe.trans hd.symm)
        exact hzm (hz'.symm.trans (congrArg src hfm))
      · exact hz.2 (List.mem_map.mpr ⟨f, mem_removeAt.mpr ⟨hf,hfe⟩, hz'⟩)
    obtain ⟨hx, hp⟩ := a.other z hfree hz.1
    exact ⟨Forest.marked_grow.mpr (Or.inr hx), hp⟩

theorem SearchInv.grow (h : SearchInv E c M p F)
    (he : e ∈ E) (ht : p.slack c e = 0) (hb : F.boundary e) (ha : F.alt (src e) = some P)
    (hm : m ∈ M) (hd : dst m = dst e) :
    SearchInv E c M p (F.grow m (e :: removeAt P (dst e))) := by
  have hv : dst m ∉ F.seen := hd.symm ▸ hb.2
  refine ⟨h.dual, fun u hu => Forest.marked_grow.mpr (Or.inr (h.roots u hu)),
    fun f hf => Forest.balanced_grow h.dual.matching hm hf (h.balanced f hf), ?_, ?_⟩
  · intro v hv'
    rcases Finset.mem_insert.mp hv' with rfl|hv'
    · exact dst_mem hm
    · exact h.subset _ hv'
  · intro u Q hq
    simp only [Forest.grow] at hq
    split at hq
    · rename_i heq
      subst u
      injection hq with hq
      subst Q
      exact (h.paths _ P ha).swap he ht hb hm hd
    · have a := h.paths u Q hq
      have hm' := a.outside m hm hv
      refine ⟨a.matching, a.free, a.support, ?_, ?_, a.tight, ?_⟩
      · intro f hf hn
        exact a.outside f hf (fun hvf => hn (Finset.mem_insert_of_mem hvf))
      · exact fun f hf => Forest.balanced_grow a.matching hm' hf (a.balanced _ hf)
      · intro z hz hne
        obtain ⟨hx, hp⟩ := a.other z hz hne
        exact ⟨Forest.marked_grow.mpr (Or.inr hx), hp⟩

/-- At a free right endpoint, one more tight edge augments the
stored alternative. The dual remains a certificate at the new size. -/
theorem SearchInv.augment (h : SearchInv E c M p F)
    (he : e ∈ E) (ht : p.slack c e = 0) (ha : F.alt (src e) = some P)
    (hv : dst e ∉ M.map dst) :
    Dual E c (e :: P) p ∧ (e :: P).length = M.length + 1 := by
  have a := h.paths _ P ha
  have hr : dst e ∉ P.map dst := fun hr => hv ((a.support _).mp hr)
  refine ⟨⟨a.matching.cons he a.free hr, h.dual.nonneg, h.dual.left, h.dual.right, ?_, ?_,
    h.dual.feasible, ?_⟩, by rw [List.length_cons, a.length h.dual.matching]⟩
  · intro z hz
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    exact (a.other z hz.2 hz.1).2
  · intro v hv'
    exact h.dual.freeR v (fun hv => hv' (List.mem_cons_of_mem _ ((a.support v).mpr hv)))
  · intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact ht
    · exact a.tight f hf

end WM
