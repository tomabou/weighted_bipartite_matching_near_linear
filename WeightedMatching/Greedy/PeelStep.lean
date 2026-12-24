import WeightedMatching.Greedy.Peel

namespace WM.Route.Greedy
open Trie Cut Finset

variable {D k : ℕ} {V : Verts} {u v a : List ℕ} {x : Area}
  {q : Report} {r : Request} {w : Reports}

theorem layer_nonempty (ha : ∀ i ∈ a, i ∈ V) (hd : ∀ i ∈ a, d i = 0)
    (hn : ¬a.toFinset ⊆ u.toFinset) : (layer (V \ u.toFinset) d 0).Nonempty := by
  obtain ⟨i,hi,hh⟩ := Finset.not_subset.mp hn
  exact ⟨i,mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha _ (List.mem_toFinset.mp hi),hh⟩,
    (hd _ (List.mem_toFinset.mp hi)).le⟩⟩

theorem trim_cut (g : Ground x D k) (h : Steady x u) (hq : Maximal x q)
    (hn : ¬Done u.toFinset q.1) :
    let S := x.2.1.toFinset \ u.toFinset
    let l := Scan.both (area x (mask x.1.1 u) q)
    Scan.Found S (induced x.2.2.toFinset S) unit (8*x.1.2.1) l ∧
      Done (l++u).toFinset q.1 := by
  let S := x.2.1.toFinset \ u.toFinset
  let F := induced x.2.2.toFinset S
  let R := x.1.2.2
  let d := high q.2.1 q.2.2
  let e := low q.2.1 q.2.2
  obtain ⟨_,E',r,hr,he,hf⟩ := hq
  have ha : (layer S d 0).Nonempty := layer_nonempty hr.legal.left hr.high (not_or.mp hn).1
  have hb : (layer S e 0).Nonempty := layer_nonempty hr.legal.right hr.low (not_or.mp hn).2
  have hs : F ⊆ x.2.2.toFinset := induced_sub _ _
  have hc := unweighted_cut hr.layout hr.ok hr.erase (induced_closed _ S) (hs.trans he)
    (fun _ hm => hf _ (hs hm)) (smaller_range g S sdiff_subset) hr.limit.ge ha hb
  have h0 : (layer S (Cut.choose S unit R d e) 0).Nonempty := by unfold Cut.choose; split <;> assumption
  have hp := layer_pos unit (by simp [unit]) h0
  have hh := ((matching_area g h q).chosen (8*x.1.2.1) R).found hc hp
  refine ⟨hh.1,?_⟩
  rw [List.toFinset_append]
  have sub : ∀ a : List ℕ, ∀ f : Rank, (∀ i ∈ a, i ∈ x.2.1.toFinset) →
      (∀ i ∈ a, f i = 0) → f = Cut.choose S unit R d e →
      a.toFinset ⊆ (Scan.both (area x (mask x.1.1 u) q)).toFinset ∪ u.toFinset := by
    intro a f hi hz he i hm
    by_cases hu : i ∈ u.toFinset
    · exact mem_union_right _ hu
    · apply mem_union_left
      apply hh.2
      have hd : Cut.choose S unit R d e i = 0 := by rw [← he,hz _ (List.mem_toFinset.mp hm)]
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi _ (List.mem_toFinset.mp hm),hu⟩,hd.le⟩
  by_cases ht : 2*volume unit (layer S d R) ≤ volume unit S
  · exact .inl (sub _ d hr.legal.left hr.high (by rw [Cut.choose,if_pos ht]))
  · exact .inr (sub _ e hr.legal.right hr.low (by rw [Cut.choose,if_neg ht]))

theorem Steady.extend (g : Ground x D k) (h : Steady x u)
    (hs : 4*u.length < x.2.1.length)
    (hc : Scan.Found (x.2.1.toFinset \ u.toFinset)
      (induced x.2.2.toFinset (x.2.1.toFinset \ u.toFinset)) unit (8*x.1.2.1) v) :
    Steady x (v++u) := by
  have hn : (v++u).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hc.nodup,h.nodup,?_⟩
    intro i hi j hj he
    subst j
    exact (mem_sdiff.mp (hc.sub (List.mem_toFinset.mpr hi))).2 (List.mem_toFinset.mpr hj)
  have ht := hc.light
  have hb := hc.sparse
  have hm := card_sdiff_add_card_eq_card h.sub
  simp only [Sparse,volume_unit,List.toFinset_card_of_nodup h.nodup,
    List.toFinset_card_of_nodup hc.nodup,List.toFinset_card_of_nodup g.nodup] at ht hb hm
  refine ⟨hn,?_,?_,?_⟩
  · rw [List.toFinset_append]
    exact union_subset (hc.sub.trans sdiff_subset) h.sub
  · rw [List.length_append]; omega
  · rw [List.toFinset_append,union_comm,List.length_append,Nat.add_comm v.length]
    apply le_trans (Nat.mul_le_mul_left _ (cut_add g.graph.closed u.toFinset v.toFinset))
    rw [Nat.mul_add]
    exact Nat.add_le_add h.sparse hb

theorem step_spec (g : Ground x D k) (h : Steady x u) (hq : Maximal x q) :
    Steady x (step x u q) ∧ u.toFinset ⊆ (step x u q).toFinset ∧
      (4*(step x u q).length < x.2.1.length → Done (step x u q).toFinset q.1) := by
  simp only [step,decide_eq_true_eq]
  split
  · next hh => exact ⟨h,Subset.rfl,fun he => (hh.not_gt he).elim⟩
  · next hh =>
    split
    · next hn =>
      have hn := (alive_iff g h hq.legal).mp hn
      obtain ⟨hc,hd⟩ := trim_cut g h hq hn
      exact ⟨h.extend g (lt_of_not_ge hh) hc,by rw [List.toFinset_append]; exact subset_union_right,
        fun _ => hd⟩
    · next hn => exact ⟨h,Subset.rfl,fun _ => not_not.mp (mt (alive_iff g h hq.legal).mpr hn)⟩

theorem loop_spec (g : Ground x D k) (h : Steady x u)
    (hw : ∀ q ∈ w, Maximal x q) :
    let v := w.foldl (step x) u
    Steady x v ∧ u.toFinset ⊆ v.toFinset ∧
      (4*v.length < x.2.1.length → ∀ q ∈ w, Done v.toFinset q.1) := by
  induction w generalizing u with
  | nil => exact ⟨h,Subset.rfl,by simp⟩
  | cons q w ih =>
    obtain ⟨hs,hi,hq⟩ := step_spec g h (hw _ List.mem_cons_self)
    obtain ⟨ht,hu,hb⟩ := ih hs fun _ hm => hw _ (List.mem_cons_of_mem _ hm)
    refine ⟨ht,hi.trans hu,?_⟩
    intro he a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · have hh := card_le_card hu
      rw [List.toFinset_card_of_nodup hs.nodup,List.toFinset_card_of_nodup ht.nodup] at hh
      rw [List.foldl_cons] at he
      exact (hq (by omega)).mono hu
    · exact hb he _ ha

end WM.Route.Greedy
