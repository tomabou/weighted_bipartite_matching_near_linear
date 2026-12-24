import WeightedMatching.Greedy.PeelStep

namespace WM.Route.Greedy
open Trie Cut Finset

def price (b H : ℕ) := 16*b*H
def small (V : Verts) (a : List ℕ) := min a.length (V \ a.toFinset).card
structure Large (V : Verts) (E : Edges) (b z : ℕ) (a : List ℕ) : Prop where
  nodup : a.Nodup
  sub : a.toFinset ⊆ V
  size : z < 2*small V a
  sparse : b*cut E a.toFinset ≤ small V a

variable {D k n R H b z : ℕ} {V : Verts} {E : Edges} {u v a : List ℕ} {x : Area}
  {q : Report} {r : Requests} {w : Reports} {l : List Edge} {y : Result}

theorem covered (h : Admissible V r) (hd : ∀ a ∈ r, Done u.toFinset a) :
    demand r ≤ u.length := by
  let f := fun i => decide (i ∈ u)
  have cnt : ∀ p : List ℕ, p.toFinset ⊆ u.toFinset → (p.filter f).length = p.length := by
    intro p hp
    rw [(List.filter_eq_self (p := f)).mpr (fun i hi =>
      decide_eq_true (List.mem_toFinset.mp (hp (List.mem_toFinset.mpr hi))))]
  have hh : demand r ≤ ((all r).filter f).length := by
    induction r with
    | nil => exact le_rfl
    | cons a r ih =>
      obtain ⟨ha,hr,_⟩ := (Admissible.cons _ _ _).mp h
      specialize ih hr (fun _ hm => hd _ (List.mem_cons_of_mem _ hm))
      have ht : pending a ≤ ((support a).filter f).length := by
        rw [support,List.filter_append,List.length_append]
        rcases hd a List.mem_cons_self with hl|hl
        · rw [cnt _ hl]; exact Nat.le_add_right _ _
        · rw [cnt _ hl]; exact ha.ordered.trans (Nat.le_add_left _ _)
      rw [demand,List.map_cons,List.sum_cons,all,List.flatMap_cons,List.filter_append,List.length_append]
      exact Nat.add_le_add ht ih
  apply hh.trans
  rw [← List.toFinset_card_of_nodup (h.disjoint.filter f)]
  apply le_trans _ (List.toFinset_card_le u)
  apply card_le_card
  intro v hv
  exact List.mem_toFinset.mpr (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hv)).2)

theorem peel_spec (g : Ground x D k) (hw : ∀ q ∈ w, Maximal x q)
    (hr : Admissible x.2.1.toFinset (remaining w)) :
    Steady x (peel x w) ∧ demand (remaining w) ≤ 2*(peel x w).length := by
  obtain ⟨h,_,ht⟩ := loop_spec g (empty x) hw
  refine ⟨h,?_⟩
  by_cases ha : 4*(peel x w).length < x.2.1.length
  · have he := covered (u := peel x w) hr (by
      intro a ha'
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha'
      exact ht ha q hq)
    omega
  · have hh := hr.half
    rw [List.toFinset_card_of_nodup g.nodup] at hh
    omega

theorem combine {F : Edges} (hv : a.Nodup) (hu : u.Nodup) (hs : u.toFinset ⊆ a.toFinset)
    (hc : 8*u.length ≤ 5*a.length) (hz : z < m) (hm : 2*m ≤ a.length)
    (hl : m ≤ 2*u.length) (ha : 8*b*cut (E \ F) u.toFinset ≤ u.length)
    (hf : 16*b*F.card ≤ m) :
    Large a.toFinset E b z u := by
  have hd := card_sdiff_add_card_eq_card hs
  rw [List.toFinset_card_of_nodup hv,List.toFinset_card_of_nodup hu] at hd
  have hb := Nat.mul_le_mul_left b (cut_drop E F u.toFinset)
  rw [Nat.mul_add] at hb
  rw [mul_assoc] at hf ha
  refine ⟨hu,hs,?_,?_⟩ <;> unfold small <;> omega

theorem Pass.large (g : Ground ((n,b,R),a,l) D k)
    (h : Pass n (R+R) a.toFinset l r y)
    (hr : Admissible a.toFinset r)
    (hz : z < demand (remaining y.2))
    (hc : price b (R+R)*(fresh y.2).length ≤ demand (remaining y.2)) :
    Large a.toFinset l.toFinset b z (peel ((n,b,R),a,y.1) y.2) := by
  have he : y.1.toFinset ⊆ l.toFinset := fun _ hm =>
    List.mem_toFinset.mpr (h.subset.subset (List.mem_toFinset.mp hm))
  have hu : Ground ((n,b,R),a,y.1) D k :=
    ⟨g.graph.sub h.subset,g.nodup,⟨g.range.degrees.sub Subset.rfl he,g.range.positive,
      g.range.ratio,g.range.bound,g.range.radius⟩⟩
  have ha := admissible h.advance hr
  obtain ⟨hs,hd⟩ := peel_spec hu h.offered ha
  have hh := ha.half.trans (List.toFinset_card_le a)
  have ht := hs.sparse
  dsimp only at ht
  rw [h.free] at ht
  refine combine g.nodup hs.nodup hs.sub hs.limit hz hh hd ht ?_
  apply le_trans (Nat.mul_le_mul_left _ ((List.toFinset_card_le _).trans h.paths.size))
  rw [← mul_assoc]; exact hc

end WM.Route.Greedy
