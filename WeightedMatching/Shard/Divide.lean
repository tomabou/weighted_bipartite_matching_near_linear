import WeightedMatching.Shard.Pile
namespace WM.Route.Shard
open Cut Repair Panel Finset
variable {p : Rule} {V S : Verts} {J : Edges} {m m' : Mass} {d θ : ℕ}
  {x a b y : Piece} {l q : Pile} {w : List ℕ}

theorem divide_perm (h : Ready p d θ J V m y) (hs : S ⊆ V)
    (ha : Ready p d θ J (V \ S) m' a) (hb : Ready p d θ J S m' b) :
    (points a ++ points b).Perm (points y) ∧ rank a+rank b+1 = rank y := by
  have ht : (points a ++ points b).Perm (points y) := by
    apply List.perm_of_nodup_nodup_toFinset_eq _ h.points.1
    · rw [List.toFinset_append,← verts,← verts,← verts,ha.points.2,hb.points.2,h.points.2,
        sdiff_union_of_subset hs]
    · refine List.nodup_append.mpr ⟨ha.points.1,hb.points.1,?_⟩
      intro v hv u hu h'
      subst u
      have hx : v ∈ verts a := List.mem_toFinset.mpr hv
      have hy : v ∈ verts b := List.mem_toFinset.mpr hu
      rw [ha.points.2] at hx; rw [hb.points.2] at hy
      exact (mem_sdiff.mp hx).2 hy
  refine ⟨ht,?_⟩
  have := ht.length_eq
  rw [List.length_append,ha.length,hb.length,h.length] at this
  have := h.rank; have := ha.rank; have := hb.rank; omega

theorem Correct.divided (h : Correct p d θ J x (y::l,q)) (hy : Ready p d θ J V m y)
    (hf : Scan.Found V (induced J V) m (ratio p) w)
    (ha : Ready p d θ J (V \ w.toFinset) (charged m θ (border (induced J V) w.toFinset)) a)
    (hb : Ready p d θ J w.toFinset (charged m θ (border (induced J V) w.toFinset)) b)
    (hd : 2*(integral a+integral b)+volume m w.toFinset ≤ 2*integral y) :
    Correct p d θ J x (a::b::l,q) ∧ rank a+rank b+1 = rank y := by
  obtain ⟨hm,hr⟩ := divide_perm hy hf.sub ha hb
  refine ⟨⟨?_,h.done,?_,?_⟩,hr⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact ⟨_,_,ha⟩
    rcases List.mem_cons.mp hc with rfl|hc
    · exact ⟨_,_,hb⟩
    · exact h.todo c (List.mem_cons_of_mem _ hc)
  · simp only [listed_cons,← List.append_assoc]
    exact ((hm.append_right _).append_right _).trans h.perm
  · obtain ⟨k,he,ht,hv⟩ := h.supply
    let c := cut (induced J V) w.toFinset
    have hs : kept J b+kept J a+c = kept J y := by
      have hc := edge_split (induced_closed J V) w.toFinset
      rw [induced_twice J hf.sub,induced_twice J (show V \ w.toFinset ⊆ V from sdiff_subset)] at hc
      unfold kept; rw [hb.points.2,ha.points.2,hy.points.2]; exact hc
    have hu : active a + active b = active y + 2*θ*c := by
      obtain ⟨hl,hr⟩ := side_mass (induced_closed J V) w.toFinset
      unfold active c
      rw [ha.ok.size,hb.ok.size,hy.ok.size,volume_charged,volume_charged,hl,hr]
      have := volume_sub m hf.sub
      ring_nf; omega
    have hf' : ratio p*c ≤ volume m w.toFinset := hf.sparse
    refine ⟨k+c,?_⟩
    simp only [total_cons,mul_add] at he ht hv ⊢
    omega

theorem Partition.length (h : Partition p d θ J x l) : l.length ≤ (points x).length := by
  rw [← h.perm.length_eq]
  have hb := h.blocks
  clear h
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨V,m,ha,_⟩ := hb _ List.mem_cons_self
    have := ih (fun b he => hb _ (List.mem_cons_of_mem _ he))
    have := card_pos.mpr ha.ne
    rw [listed_cons,List.length_append,List.length_cons,ha.length]; omega

theorem Partition.mass {g : ℕ} (hp : Rules p g d θ) (hx : Ready p d θ J V m x)
    (h : Partition p d θ J x l) : total active l ≤ 2*active x := by
  obtain ⟨k,_,hb,he⟩ := h.supply
  have hi := reserve_bound (logOf p) (active x) (by
    rw [active,hx.ok.size]; have := hx.fit; omega)
  have hh := (Nat.mul_le_mul_right k hp.small).trans hb
  change _ ≤ 2*reserveCost (active x) at hh
  have hl : 1 ≤ logOf p := le_trans (by decide : 1 ≤ 2) hp.game.log
  have hu := Nat.le_of_mul_le_mul_left
    (show logOf p*(2*θ*k) ≤ logOf p*active x by ring_nf at hh ⊢; omega) hl
  omega

end WM.Route.Shard
