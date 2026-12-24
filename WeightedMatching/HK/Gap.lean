import WeightedMatching.HK.Credit

/-! A short-path gap bound by summing labels, with no need to decompose
the symmetric difference into paths. -/
namespace WM.HK
open Finset
variable {W : Type} {G : Instance W} {s : RAM W} {M P : Edges W} {m : Mode}
variable {us : List ℕ}

theorem Stored.sum_rank (h : Stored G s M) :
    ∑ v ∈ range G.r, rank s v = ∑ u ∈ (M.map src).toFinset, label s u := by
  have he : (∑ v ∈ (M.map dst).toFinset, rank s v) = ∑ v ∈ range G.r, rank s v := by
    apply sum_subset h.valid.right_subset
    intro v hv hn
    cases ha : s.2 v with
    | none => exact rank_empty ha
    | some e =>
      obtain ⟨hm,rfl⟩ := (h.atRight _ (mem_range.mp hv) _).mp ha
      exact False.elim (hn (List.mem_toFinset.mpr (dst_mem hm)))
  rw [← he,List.sum_toFinset _ h.valid.right,List.sum_toFinset _ h.valid.left,
    List.map_map,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun _ he => rank_match (h.get he))

theorem perfect_sum (h : Perfect G P) (s : RAM W) {b : ℕ}
    (hs : ∀ e ∈ G.edges, label s (src e) ≤ rank s (dst e) + b) :
    ∑ u ∈ range G.l, label s u ≤ (∑ v ∈ range G.r, rank s v) + G.l*b := by
  classical
  have hl : (P.map src).toFinset = range G.l :=
    Subset.antisymm h.toMatching.left_subset (fun u hu =>
      List.mem_toFinset.mpr (h.coverL u (mem_range.mp hu)))
  have hr : (P.map dst).toFinset = range G.r :=
    Subset.antisymm h.toMatching.right_subset (fun v hv =>
      List.mem_toFinset.mpr (h.coverR v (mem_range.mp hv)))
  have hc : P.toFinset.card = G.l := by
    rw [List.toFinset_card_of_nodup h.toMatching.nodup]
    exact (h.toMatching.perfect_iff.mp h).1
  have hf : (∑ e ∈ P.toFinset, label s (src e)) ≤ ∑ e ∈ P.toFinset, (rank s (dst e)+b) :=
    Finset.sum_le_sum fun _ he => hs _ (h.sub (List.mem_toFinset.mp he))
  rw [sum_add_distrib,sum_const,hc,nsmul_eq_mul,List.sum_toFinset _ h.toMatching.nodup,
    List.sum_toFinset _ h.toMatching.nodup] at hf
  rw [← hl,← hr,List.sum_toFinset _ h.left,List.sum_toFinset _ h.right,List.map_map,List.map_map]
  exact hf

theorem Free.gap (h : Free G M us) (hs : Stored G s M) (hp : Perfect G P)
    {b : ℕ} (hle : ∀ e ∈ G.edges, label s (src e) ≤ rank s (dst e) + b) :
    ∑ u ∈ us.toFinset, label s u ≤ G.l*b := by
  have hd : Disjoint (M.map src).toFinset us.toFinset := by
    exact disjoint_left.mpr (fun u hu hv =>
      (h.space u (List.mem_toFinset.mp hv)).2 (List.mem_toFinset.mp hu))
  have hc : (M.map src).toFinset ∪ us.toFinset ⊆ range G.l :=
    union_subset hs.valid.left_subset
      (fun _ ha => mem_range.mpr (h.space _ (List.mem_toFinset.mp ha)).1)
  have hh := (sum_le_sum_of_subset_of_nonneg (f := label s) hc (fun _ _ _ => Nat.zero_le _)).trans
    (perfect_sum hp s hle)
  rw [sum_union hd,hs.sum_rank] at hh
  exact Nat.le_of_add_le_add_left hh

theorem Free.far (h : Free G M us) (hs : Stored G s M) (hp : Perfect G P)
    (hl : Labels G s m) (ha : ∀ u ∈ us, label s u = m.2) :
    us.length*m.2 ≤ G.l := by
  have hh := h.gap hs hp hl.slope
  have hh' : ∑ u ∈ us.toFinset, label s u = ∑ _ ∈ us.toFinset, m.2 :=
    sum_congr rfl (fun _ he => ha _ (List.mem_toFinset.mp he))
  rwa [hh',sum_const,List.toFinset_card_of_nodup h.nodup,nsmul_eq_mul,mul_one] at hh

theorem Free.stuck {u : ℕ} (h : Free G M (u::us)) (hs : Stored G s M)
    (hu : label s u = 1)
    (hle : ∀ e ∈ G.edges, label s (src e) ≤ rank s (dst e)) :
    ¬ ∃ P, Perfect G P := by
  rintro ⟨P,hP⟩
  have hh := h.gap hs hP (b := 0) (by simpa using hle)
  have ht := single_le_sum (s := (u::us).toFinset) (f := label s)
    (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr List.mem_cons_self)
  omega

end WM.HK
