import WeightedMatching.HK.Basic

/-! Swaps, including the reverse swap on a retreat, are performed at
one right endpoint. They carry a certificate of exactly the free left
vertices. -/
namespace WM.HK
open Machine

variable {W : Type} {s : RAM W} {G : Instance W} {M : Edges W}
variable {i j u v h : ℕ} {e a : Edge W} {r : Edges W} {us : List ℕ}

theorem Stored.node (hs : Stored G s M) (i h : ℕ) (r : Edges W) :
    Stored G (HK.node s i h r) M := ⟨hs.valid,hs.atRight⟩

theorem Stored.get (hs : Stored G s M) (he : e ∈ M) : s.2 (dst e) = some e :=
  (hs.atRight _ (G.bounds _ (hs.valid.sub he)).2 _).mpr ⟨he,rfl⟩

theorem Stored.empty (hs : Stored G s M) (hn : s.2 v = none) :
    v ∉ M.map dst := by
  intro hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  rw [hs.get ha] at hn
  contradiction

theorem Stored.replace (hs : Stored G s M) (he : e ∈ G.edges) (hu : src e ∉ M.map src) :
    Stored G (occupy s e) (e :: removeAt M (dst e)) := by
  constructor
  · apply (hs.valid.filter _).cons he _ (free_removeAt M (dst e))
    intro hm
    obtain ⟨a,ha,hx⟩ := List.mem_map.mp hm
    exact hu (List.mem_map.mpr ⟨a,(List.mem_filter.mp ha).1,hx⟩)
  · intro v hv a
    simp only [occupy,put,List.mem_cons,mem_removeAt]
    split
    · rename_i h
      subst v
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨Or.inl rfl,rfl⟩
      · rintro ⟨rfl | ⟨_,hn⟩,hv⟩
        · rfl
        · contradiction
    · rw [hs.atRight v hv]
      constructor
      · rintro ⟨ha,rfl⟩
        exact ⟨Or.inr ⟨ha,by assumption⟩,rfl⟩
      · rintro ⟨rfl | ⟨ha,_⟩,heq⟩
        · exact False.elim (by rename_i hne; exact hne heq.symm)
        · exact ⟨ha,heq⟩

theorem Free.first (h : Free G M (u::us)) : u < G.l ∧ u ∉ M.map src :=
  h.space _ List.mem_cons_self

theorem Free.tail (h : Free G M (u::us)) {j : ℕ} (hj : j ∈ us) :
    j < G.l ∧ j ∉ M.map src := h.space _ (List.mem_cons_of_mem _ hj)

theorem Stored.finish (hs : Stored G s M) (he : e ∈ G.edges)
    (h : Free G M (src e::us)) (hv : s.2 (dst e) = none) :
    Stored G (occupy s e) (e::M) ∧ Free G (e::M) us := by
  have hn := hs.empty hv
  have hm := hs.replace he h.first.2
  have heq : removeAt M (dst e) = M := by
    apply List.filter_eq_self.mpr
    intro a ha
    have hd : dst a ≠ dst e := fun h => hn (List.mem_map.mpr ⟨a,ha,h⟩)
    simp [hd]
  rw [heq] at hm
  obtain ⟨hhead,htail⟩ := List.nodup_cons.mp h.nodup
  refine ⟨hm,htail,?_,?_⟩
  · intro j hj
    obtain ⟨hj',hfree⟩ := h.tail hj
    refine ⟨hj',?_⟩
    simp only [List.map_cons,List.mem_cons,not_or]
    exact ⟨fun heq => hhead (heq ▸ hj),hfree⟩
  · have hc := h.count
    simp only [List.length_cons] at *
    omega

theorem Stored.swap (hs : Stored G s M) (he : e ∈ G.edges)
    (h : Free G M (src e::us)) (ha : a ∈ M) (hd : dst a = dst e) :
    Stored G (occupy s e) (e::removeAt M (dst e)) ∧
      Free G (e::removeAt M (dst e)) (src a::us) := by
  have hm := hs.replace he h.first.2
  have hne : src a ≠ src e := fun h' => h.first.2 (List.mem_map.mpr ⟨a,ha,h'⟩)
  obtain ⟨hhead,htail⟩ := List.nodup_cons.mp h.nodup
  have hna : src a ∉ us := fun h' => (h.tail h').2 (src_mem ha)
  refine ⟨hm,List.nodup_cons.mpr ⟨hna,htail⟩,?_,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · refine ⟨(G.bounds _ (hs.valid.sub ha)).1,?_⟩
      simp only [List.map_cons,List.mem_cons,hne,false_or]
      intro hx
      obtain ⟨b,hb,hba⟩ := List.mem_map.mp hx
      obtain ⟨hb,hne'⟩ := mem_removeAt.mp hb
      exact hne' ((congrArg dst (hs.valid.src_unique hb ha hba)).trans hd)
    · obtain ⟨hj',hf⟩ := h.tail hj
      refine ⟨hj',?_⟩
      simp only [List.map_cons,List.mem_cons,not_or]
      refine ⟨fun hx => hhead (hx ▸ hj),?_⟩
      intro hx
      obtain ⟨b,hb,hj'⟩ := List.mem_map.mp hx
      exact hf (List.mem_map.mpr ⟨b,(mem_removeAt.mp hb).1,hj'⟩)
  · have hp := (List.perm_ext_iff_of_nodup hm.valid.right hs.valid.right).mpr (by
      intro v
      rw [List.map_cons,List.mem_cons]
      constructor
      · rintro (rfl | hv)
        · exact List.mem_map.mpr ⟨a,ha,hd⟩
        · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
          exact dst_mem (mem_removeAt.mp hb).1
      · intro hv
        by_cases hv' : v = dst e
        · exact Or.inl hv'
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
        exact Or.inr (dst_mem (mem_removeAt.mpr ⟨hb,hv'⟩)))
    have hc := hp.length_eq
    simp only [List.length_map] at hc
    rw [hc,List.length_cons]
    exact h.count

end WM.HK
