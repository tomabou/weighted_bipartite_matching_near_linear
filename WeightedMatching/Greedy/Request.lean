import WeightedMatching.Greedy.Graph

namespace WM.Route.Greedy
open Trie Cut Finset
abbrev Pair := List ℕ × List ℕ
abbrev Request := Pair × List Shipment
abbrev Report := Request × Settings × State
def tokens (a : List ℕ) : Source := a.map fun v => (v,v)
def starts (p : List Shipment) := (p.map startOf).map Prod.fst
def ends (p : List Shipment) := (p.map endOf).map Prod.fst
def goals (n : ℕ) (b : List ℕ) := group n id b
def unused (x : Settings) (s : State) (b : List ℕ) :=
  b.filter fun v => (slots x (room s) v).head?.isSome

def pending (r : Request) := r.1.1.length
def support (r : Request) := r.1.1 ++ r.1.2

structure Legal (V : Verts) (r : Request) : Prop where
  ordered : r.1.1.length ≤ r.1.2.length
  nodup : (support r).Nodup
  inside : ∀ v ∈ support r, v ∈ V

structure Fills (a : Pair) (r : Request) : Prop where
  src : (r.1.1 ++ starts r.2).Perm a.1
  dst : (r.1.2 ++ ends r.2).Perm a.2

structure Single (E : Edges) (H : ℕ) (p : List Shipment) : Prop where
  paths : ∀ a ∈ p, Walk E (startOf a).1 (steps a) (endOf a).1 ∧ (steps a).length ≤ H
  unique : (channels p).Nodup

structure Offered (V : Verts) (E : Edges) (H : ℕ) (r : Request) (q : Report) : Prop where
  legal : Legal V q.1
  fills : Fills r.1 (q.1.1,sent q.2.2)
  log : q.1.2 = sent q.2.2 ++ r.2
  layout : Layout q.2.1 V E
  ok : Ok q.2.1 V E (tokens r.1.1) (goals (bits q.2.1) r.1.2) q.2.2
  erase : Route.erase q.2.1
  limit : height q.2.1 = H
  high : ∀ v ∈ q.1.1.1, Cut.high q.2.1 q.2.2 v = 0
  low : ∀ v ∈ q.1.1.2, Cut.low q.2.1 q.2.2 v = 0

variable {x : Settings} {V : Verts} {E : Edges} {l : Source} {s : State} {a b : List ℕ}
  {v n H : ℕ} {r r' : Request} {q : Report} {p : List Shipment}

theorem lengths (h : Fills (a,b) r) :
    r.1.1.length+r.2.length = a.length ∧ r.1.2.length+r.2.length = b.length := by
  have := h.src.length_eq
  have := h.dst.length_eq
  simp only [List.length_append,starts,ends,List.length_map] at *
  exact ⟨‹_›,‹_›⟩

theorem Legal.left (h : Legal V r) : ∀ v ∈ r.1.1, v ∈ V :=
  fun _ hv => h.inside _ (List.mem_append_left _ hv)
theorem Legal.right (h : Legal V r) : ∀ v ∈ r.1.2, v ∈ V :=
  fun _ hv => h.inside _ (List.mem_append_right _ hv)
theorem Legal.size (h : Legal V r) : r.1.1.length + r.1.2.length ≤ V.card := by
  rw [← List.length_append,← support,← List.toFinset_card_of_nodup h.nodup]
  exact Finset.card_le_card (fun _ hv => h.inside _ (List.mem_toFinset.mp hv))

theorem Legal.tokens (h : Legal V r) : Within V (Greedy.tokens r.1.1) := by
  intro a ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  exact h.left _ hv

theorem count_map (l : Source) (v : ℕ) : (l.map Prod.fst).count v = freq l v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [freq_cons,List.map_cons,List.count_cons,ih]
    simp [beq_iff_eq]

theorem goals_count (g : Layout x V E) (hb : ∀ v ∈ b, v ∈ V) (hv : v ∈ V) :
    free x (goals (bits x) b) v = b.count v := by
  have hi : Bounded (bits x) id b := fun _ ha => g.vertex _ (hb _ ha)
  have hh : slots x (goals (bits x) b) v = segment id b v :=
    bucket_group hi (g.vertex v hv)
  rw [free,hh,List.count_eq_length_filter,segment]
  have he : (fun u : ℕ => decide (id u = v)) = (fun u => u == v) := by
    funext u; by_cases h : u = v <;> simp [h]
  rw [he]

theorem goals_correct (g : Layout x V E) (hb : ∀ v ∈ b, v ∈ V) (hn : b.Nodup)
    (h : Ok x V E l (goals (bits x) b) s) :
    (unused x s b ++ ends (sent s)).Perm b := by
  apply List.perm_iff_count.mpr
  intro v
  rw [List.count_append]
  by_cases hv : v ∈ V
  · have he := end_count h hv
    rw [goals_count g hb hv,← count_map] at he
    have hs := List.nodup_iff_count_le_one.mp hn v
    unfold ends unused
    cases hh : slots x (room s) v with
    | nil =>
      have hz : v ∉ b.filter (fun v => (slots x (room s) v).head?.isSome) := by simp [hh]
      rw [List.count_eq_zero_of_not_mem hz]
      simp only [free,hh,List.length_nil] at he; omega
    | cons i a =>
      rw [List.count_filter (by simp [hh])]
      simp only [free,hh,List.length_cons] at he; omega
  · have ha : v ∉ b := fun h => hv (hb _ h)
    have hx : v ∉ unused x s b := fun h => ha (List.mem_filter.mp h).1
    have hz : v ∉ ends (sent s) := by
      intro he
      obtain ⟨a,hA,rfl⟩ := List.mem_map.mp he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hA
      exact hv (h.actions.entries _ hp).2.1
    simp [List.count_eq_zero_of_not_mem,ha,hx,hz]

theorem fills_legal (hr : Legal V r) (h : Fills r.1 (r'.1,p)) : Legal V r' := by
  obtain ⟨hs,ht⟩ := lengths h
  have hh := h.src.append h.dst
  have hm : (support r').Sublist ((r'.1.1 ++ starts p) ++ (r'.1.2 ++ ends p)) :=
    (List.sublist_append_left _ _).append (List.sublist_append_left _ _)
  refine ⟨?_,hm.nodup (hh.nodup_iff.mpr hr.nodup),fun v hv => hr.inside v (hh.mem_iff.mp (hm.subset hv))⟩
  apply Nat.le_of_add_le_add_right (b := p.length)
  dsimp only at hs ht
  rw [hs,ht]; exact hr.ordered

end WM.Route.Greedy
