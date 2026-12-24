import WeightedMatching.Greedy.Batch

namespace WM.Route.Greedy
open Machine Cut Finset

def Served (V : Verts) (E : Edges) (H c : ℕ) (pairs : List Pair) (r : Requests) :=
  Admissible V r ∧ List.Forall₂ Fills pairs r ∧
  (∀ a ∈ logs r, Walk E (startOf a).1 (steps a) (endOf a).1 ∧ (steps a).length ≤ H) ∧
  ∀ e, crossing (joined (logs r)) e ≤ c

variable {V : Verts} {E : Edges} {p t : List Shipment} {l : List Edge}
  {H n z c : ℕ} {r : Requests} {q : Reports} {a : Request} {b : Report} {u : Result}
  {pairs : List Pair}

theorem Advances.sub (h : Advances a b) : support b.1 ⊆ support a := by
  intro v hv
  rcases List.mem_append.mp hv with hx|hx
  · exact List.mem_append_left _ (h.1.src.mem_iff.mp (List.mem_append_left _ hx))
  · exact List.mem_append_right _ (h.1.dst.mem_iff.mp (List.mem_append_left _ hx))

theorem Advances.legal (h : Advances a b) (ha : Legal V a) : Legal V b.1 :=
  fills_legal ha h.1

theorem Admissible.cons (V : Verts) (a : Request) (r : Requests) :
    Admissible V (a::r) ↔ Legal V a ∧ Admissible V r ∧ List.Disjoint (support a) (all r) := by
  constructor
  · intro h
    obtain ⟨_,ht,hd⟩ := List.nodup_append.mp h.disjoint
    refine ⟨h.legal _ List.mem_cons_self,⟨fun _ ha => h.legal _ (List.mem_cons_of_mem _ ha),ht⟩,?_⟩
    exact fun v hv hw => hd v hv v hw rfl
  · rintro ⟨ha,hr,hd⟩
    refine ⟨fun b hb => ?_,List.nodup_append.mpr ⟨ha.nodup,hr.disjoint,?_⟩⟩
    · rcases List.mem_cons.mp hb with rfl|hb
      · exact ha
      · exact hr.legal _ hb
    · intro v hv w hw he; subst w; exact hd hv hw

theorem Admissible.total (h : Admissible V r) : 2*demand r ≤ (all r).length := by
  induction r with
  | nil => simp [demand,all]
  | cons a r ih =>
    obtain ⟨ha,hr,_⟩ := (Admissible.cons _ _ _).mp h
    have := ih hr
    have := ha.ordered
    simp only [demand,pending,all,List.flatMap_cons,List.map_cons,List.sum_cons,List.length_append,
      support] at *
    omega

theorem Admissible.half (h : Admissible V r) : 2*demand r ≤ V.card := by
  apply h.total.trans
  rw [← List.toFinset_card_of_nodup h.disjoint]
  refine card_le_card fun v hv => ?_
  obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
  exact (h.legal _ ha).inside _ hh

theorem new_subset (h : List.Forall₂ Advances r q) : all (remaining q) ⊆ all r := by
  induction h with
  | nil => exact List.Subset.refl _
  | cons ha _ ih =>
    intro v hv; exact List.mem_append.mpr ((List.mem_append.mp hv).imp (fun x => ha.sub x) (fun x => ih x))

theorem admissible (h : List.Forall₂ Advances r q) (hr : Admissible V r) :
    Admissible V (remaining q) := by
  induction h with
  | nil => exact hr
  | cons ha h ih =>
    obtain ⟨hx,hy,hd⟩ := (Admissible.cons _ _ _).mp hr
    exact (Admissible.cons _ _ _).mpr ⟨ha.legal hx,ih hy,fun _ hv hw =>
      hd (ha.sub hv) (new_subset h hw)⟩

theorem consume (h : List.Forall₂ Advances r q) :
    demand (remaining q) + (fresh q).length = demand r := by
  induction h with
  | nil => rfl
  | @cons a b r q ha _ ih =>
    have hh : b.1.1.1.length+(sent b.2.2).length = a.1.1.length := (lengths ha.1).1
    simp only [demand,remaining,fresh,pending,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.length_append] at ih hh ⊢
    omega

theorem split_logs (h : List.Forall₂ Advances r q) :
    (logs (remaining q)).Perm (fresh q ++ logs r) := by
  induction h with
  | nil => exact List.Perm.refl _
  | @cons a b r q ha _ ih =>
    change (b.1.2 ++ logs (remaining q)).Perm ((sent b.2.2 ++ fresh q) ++ (a.2 ++ logs r))
    rw [ha.2,List.append_assoc,List.append_assoc]
    apply List.Perm.append_left
    apply (ih.append_left a.2).trans
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem Advances.fills {p : Pair} (h : Advances a b) (hf : Fills p a) : Fills p b.1 := by
  constructor
  · rw [h.2,starts,List.map_append,List.map_append,← List.append_assoc]
    exact (h.1.src.append_right _).trans hf.src
  · rw [h.2,ends,List.map_append,List.map_append,← List.append_assoc]
    exact (h.1.dst.append_right _).trans hf.dst

theorem more_fills (h : List.Forall₂ Advances r q) (hf : List.Forall₂ Fills pairs r) :
    List.Forall₂ Fills pairs (remaining q) := by
  induction h generalizing pairs with
  | nil => exact hf
  | cons ha _ ih =>
    cases hf with
    | cons hx hy => exact .cons (ha.fills hx) (ih hy)

theorem Pass.served (h : Pass n H V l r u) (hr : Served V l.toFinset H c pairs r) :
    Served V l.toFinset H (c+1) pairs (remaining u.2) := by
  obtain ⟨ha,hb,hc,hd⟩ := hr
  have hl := split_logs h.advance
  refine ⟨admissible h.advance ha,more_fills h.advance hb,?_,?_⟩
  · intro a ha
    exact (List.mem_append.mp (hl.mem_iff.mp ha)).elim (h.paths.paths _) (hc _)
  · intro e
    rw [joined,crossing_perm (hl.flatMap_right steps),List.flatMap_append,crossing_append,add_comm]
    exact Nat.add_le_add (hd e) (crossing_single h.paths.unique e)

end WM.Route.Greedy
