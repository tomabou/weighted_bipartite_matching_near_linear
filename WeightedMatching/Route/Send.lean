import WeightedMatching.Route.Labels

namespace WM.Route
open Machine Trie
variable {x : Settings} {V : Verts} {E : Edges} {r : Rows} {f : Flow}
  {i v : ℕ} {a d : Dart} {e : Edge} {p : Path}

theorem dart_eq (h : a.1 = d.1) : a = d ∨ a = rev d := by
  rcases a with ⟨a,_|_⟩ <;> rcases d with ⟨d,_|_⟩ <;> simp_all [rev]

def Augment (x : Settings) (E : Edges) (f : Flow) (p : Path) :=
  (p.map Prod.fst).Nodup ∧ ∀ d ∈ p, d.1 ∈ E ∧ avail x f d

variable (g : Layout x V E)
include g

theorem units_alter (hd : d.1 ∈ E) (he : e ∈ E) (f : Flow) :
    units x (alter x f d) e =
      if e = d.1 then (if d.2 then units x f d.1+1 else units x f d.1-1) else units x f e := by
  rw [units,alter,at_put _ _ _ (g.edge _ hd) (g.edge _ he)]
  by_cases hx : e = d.1
  · subst e; rw [if_pos rfl,if_pos rfl]
  · rw [if_neg hx,if_neg (fun h => hx (g.unique _ he _ hd h))]
    rfl

theorem alter_bound (ha : avail x f d) :
    if d.2 then units x f d.1 < 2*capacity x else 0 < units x f d.1 := by
  have := g.pos
  unfold avail openD at ha
  split_ifs at ha ⊢ <;> simp_all only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] <;> omega

theorem Valid.alter (h : Valid x V E r f) (hd : d.1 ∈ E)
    (ha : avail x f d) (hl : Descent x r d) : Valid x V E r (Route.alter x f d) := by
  refine ⟨h.bound,h.rowOK,?_,?_⟩
  · intro e he
    rw [units_alter g hd he]
    split
    · have hh := alter_bound g ha
      have hb := h.limit _ hd
      split <;> split at hh <;> omega
    · exact h.limit _ he
  · intro a he hv
    by_cases hh : a.1 = d.1
    · rcases dart_eq hh with rfl|rfl
      · exact h.labels _ hd ha
      · rw [tail_rev,head_rev]
        unfold Descent at hl
        constructor
        · omega
        · intro hx; omega
    · rw [avail,units_alter g hd he,if_neg hh] at hv
      exact h.labels _ he hv

theorem Augment.pop (h : Augment x E f (d::p)) :
    Augment x E (alter x f d) p := by
  obtain ⟨hne,hn⟩ := List.nodup_cons.mp h.1
  refine ⟨hn,fun a ha => ?_⟩
  obtain ⟨he,hh⟩ := h.2 a (List.mem_cons_of_mem _ ha)
  have hd := (h.2 d List.mem_cons_self).1
  refine ⟨he,?_⟩
  rw [avail,units_alter g hd he,if_neg (fun hx => hne (List.mem_map.mpr ⟨a,ha,hx⟩))]
  exact hh

theorem Valid.after (h : Valid x V E r f) (ha : Augment x E f p)
    (hp : ∀ d ∈ p, Descent x r d) : Valid x V E r (pour x f p) := by
  induction p generalizing f with
  | nil => exact h
  | cons a p ih =>
    obtain ⟨he,hv⟩ := ha.2 a List.mem_cons_self
    exact ih (h.alter g he hv (hp a List.mem_cons_self)) (ha.pop g)
      (fun d hd => hp _ (List.mem_cons_of_mem _ hd))

theorem units_pour_ne (ha : Augment x E f p) (he : e ∈ E)
    (hn : e ∉ p.map Prod.fst) : units x (pour x f p) e = units x f e := by
  induction p generalizing f with
  | nil => rfl
  | cons d p ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at hn
    exact (ih (ha.pop g) hn.2).trans (by rw [units_alter g (ha.2 d List.mem_cons_self).1 he,if_neg hn.1])

end WM.Route
