import WeightedMatching.Route.Balance
import WeightedMatching.Trie.Unique

namespace WM.Route
open Machine Trie
def joined (l : List Shipment) := l.flatMap steps
def channels (l : List Shipment) := (joined l).map Prod.fst
def crossing (p : Path) (e : Edge) := (p.filter fun d => decide (d.1 = e)).length

structure Routes (E : Edges) (l : List Shipment) (C : ℕ) : Prop where
  walk : ∀ a ∈ l, Walk E (startOf a).1 (steps a) (endOf a).1
  load : ∀ e, crossing (joined l) e ≤ C

variable {x : Settings} {V : Verts} {E : Edges} {r : Rows} {f : Flow}
  {i v : ℕ} {a d : Dart} {e : Edge} {p : Path} {l : List Shipment}

theorem joined_length (l : List Shipment) : (joined l).length = mass l := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    rw [joined,List.flatMap_cons,List.length_append,← joined,ih]
    rfl

theorem LogOf.entries (h : LogOf x V E f l) :
    ∀ a ∈ l, (startOf a).1 ∈ V ∧ (endOf a).1 ∈ V ∧
      Walk E (startOf a).1 (steps a) (endOf a).1 ∧ (steps a).length ≤ height x := by
  induction h with
  | nil => simp
  | add _ ha hb hw _ hh ih =>
    intro a hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact ⟨ha,hb,hw,hh⟩
    · exact ih a hm

theorem LogOf.inside (h : LogOf x V E f l) : ∀ e ∈ channels l, e ∈ E := by
  intro e he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
  obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hd
  exact (h.entries _ ha).2.2.1.mem _ hp

theorem LogOf.count (h : LogOf x V E f l) : (channels l).length ≤ height x*l.length := by
  rw [channels,List.length_map,joined_length]; exact h.size

theorem crossing_perm {p q : Path} (h : p.Perm q) (e : Edge) : crossing p e = crossing q e :=
  (h.filter _).length_eq

theorem crossing_append (p q : Path) (e : Edge) :
    crossing (p++q) e = crossing p e + crossing q e := by simp [crossing]

theorem crossing_single {p : Path} (h : (p.map Prod.fst).Nodup) (e : Edge) : crossing p e ≤ 1 := by
  induction p with
  | nil => simp [crossing]
  | cons d p ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    by_cases he : d.1 = e
    · have hh : p.filter (fun a => decide (a.1 = e)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        simp only [decide_eq_true_eq]
        exact fun hh => hn (List.mem_map.mpr ⟨a,ha,hh.trans he.symm⟩)
      simp [crossing,he,hh]
    · simpa [crossing,he] using ih hd

variable (g : Layout x V E)
include g

theorem LogOf.zero (h : LogOf x V E f l) (he : e ∈ E) (hm : e ∉ channels l) :
    units x f e = capacity x := by
  induction h with
  | nil => exact units_zero _ _
  | add _ _ _ _ ha _ ih =>
    simp only [channels,joined,List.flatMap_cons,steps,List.map_append,List.mem_append,not_or] at hm
    exact (units_pour_ne g ha he hm.1).trans (ih hm.2)

theorem used_up (h : Augment x E f p) (hd : d ∈ p) (hm : erase x) :
    units x (pour x f p) d.1 ≠ capacity x := by
  induction p generalizing f with
  | nil => contradiction
  | cons a p ih =>
    rcases List.mem_cons.mp hd with rfl|hd
    · have ha := (h.2 _ List.mem_cons_self)
      change units x (pour x (alter x f d) p) d.1 ≠ _
      rw [units_pour_ne g (h.pop g) ha.1 (List.nodup_cons.mp h.1).1,units_alter g ha.1 ha.1,
        if_pos rfl]
      have hh := ha.2
      simp only [avail,openD,hm,if_true,decide_eq_true_eq] at hh
      have := g.pos
      split <;> omega
    · exact ih (h.pop g) hd

theorem LogOf.erased (h : LogOf x V E f l) (hm : erase x) :
    (channels l).Nodup ∧ ∀ e ∈ E, (units x f e = capacity x ↔ e ∉ channels l) := by
  induction h with
  | nil => simp [channels,joined]
  | @add f s a b p h ha hb hw hp hh ih =>
    have he : channels ((a,b,p)::s) = p.map Prod.fst ++ channels s := by
      simp [channels,joined,steps]
    rw [he]
    constructor
    · apply List.nodup_append.mpr
      refine ⟨hp.1,ih.1,?_⟩
      intro e hm' c hc h'
      subst c
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm'
      obtain ⟨hk,hu⟩ := hp.2 _ hd
      simp only [avail,openD,hm,if_true,decide_eq_true_eq] at hu
      exact (ih.2 _ hk).mp hu hc
    · intro e he
      by_cases hx : e ∈ p.map Prod.fst
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
        have hn := used_up g hp hd hm
        simp [hn,List.mem_map.mpr ⟨d,hd,rfl⟩]
      · rw [units_pour_ne g hp he hx,ih.2 _ he,List.mem_append,or_iff_right hx]

end WM.Route
