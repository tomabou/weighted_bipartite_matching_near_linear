import WeightedMatching.Parallel.Basic

namespace WM

variable {W : Type} {G : Instance W}

theorem Simple.card (h : Simple G) : G.m ≤ G.l * G.r := by
  have hs : (G.edges.map (address G.r)).toFinset ⊆ Finset.range (G.l*G.r) := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    obtain ⟨hl,hr⟩ := G.bounds e he
    apply Finset.mem_range.mpr
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right G.r hl)
    rw [address,Nat.succ_mul]
    exact Nat.add_lt_add_left hr _
  have ht := Finset.card_le_card hs
  rwa [List.toFinset_card_of_nodup h,List.length_map,Finset.card_range] at ht

namespace Parallel

variable [LinearOrder W] {s : Buckets W} {M : Edges W} {e : Edge W}

def graph (G : Instance W) (s : Buckets W) :=
  G.restrict (List.filter_sublist (p := keep G.r s))

def rep (G : Instance W) (s : Buckets W) (e : Edge W) := s (address G.r e)

theorem Minimal.ends (h : Minimal G s) (he : e ∈ G.edges) :
    src (rep G s e) = src e ∧ dst (rep G s e) = dst e :=
  (address_eq (h.valid e he).1 he).mp (h.valid e he).2

theorem Minimal.mem (h : Minimal G s) (he : e ∈ G.edges) :
    rep G s e ∈ (graph G s).edges := by
  obtain ⟨ha,hh⟩ := h.valid e he
  apply List.mem_filter.mpr
  exact ⟨ha,by simp [keep,rep,hh]⟩

theorem Minimal.fixed (h : Minimal G s) (he : e ∈ (graph G s).edges) : rep G s e = e := by
  obtain ⟨ha,hk⟩ := List.mem_filter.mp he
  exact List.inj_on_of_nodup_map G.numbered (h.valid e ha).1 ha (of_decide_eq_true hk)

theorem Minimal.simple (h : Minimal G s) : Simple (graph G s) := by
  apply List.Nodup.map_on _ (graph G s).nodup
  intro e he a ha hx
  rw [← h.fixed he,← h.fixed ha]
  exact congrArg s hx

theorem Minimal.matching (h : Minimal G s) (hm : Matching G.edges M) :
    Matching (graph G s).edges (M.map (rep G s)) := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact h.mem (hm.sub ha)
  · rw [List.map_map,List.map_congr_left (f := src ∘ rep G s) (g := src) (fun _ ha => (h.ends (hm.sub ha)).1)]
    exact hm.left
  · rw [List.map_map,List.map_congr_left (f := dst ∘ rep G s) (g := dst) (fun _ ha => (h.ends (hm.sub ha)).2)]
    exact hm.right

theorem Minimal.perfect (h : Minimal G s) (hp : Perfect G M) :
    Perfect (graph G s) (M.map (rep G s)) := by
  apply (h.matching hp.toMatching).perfect_iff.mpr
  rw [List.length_map]
  exact hp.toMatching.perfect_iff.mp hp

variable [AddCommMonoid W] [IsOrderedAddMonoid W]

theorem Minimal.cost (h : Minimal G s) (hm : M ⊆ G.edges) :
    total wt (M.map (rep G s)) ≤ total wt M := by
  induction M with
  | nil => exact le_rfl
  | cons e M ih =>
    obtain ⟨he,hM⟩ := List.cons_subset.mp hm
    simp only [total,List.map_cons,List.sum_cons]
    exact add_le_add (h.low e he) (ih hM)

theorem Minimal.answer (h : Minimal G s) {a : Option (Edges W)}
    (ha : PerfectAnswer (graph G s) a) : PerfectAnswer G a := by
  have sub : (graph G s).edges.Sublist G.edges := List.filter_sublist
  have back (P : Edges W) (hp : Perfect (graph G s) P) : Perfect G P :=
    ((perfect_restrict sub).mp hp).1
  refine ⟨ha.1.trans (not_congr ⟨?_,?_⟩),?_⟩
  · rintro ⟨P,hp⟩
    exact ⟨P,back P hp⟩
  · rintro ⟨P,hp⟩
    exact ⟨_,h.perfect hp⟩
  · intro M he
    have ho := ha.2 M he
    exact ⟨back _ ho.1,fun P hp => (ho.2 _ (h.perfect hp)).trans (h.cost hp.sub)⟩

end Parallel
end WM
