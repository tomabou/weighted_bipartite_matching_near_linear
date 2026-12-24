import WeightedMatching.Greedy.Time

namespace WM.Route.Greedy
open Machine Trie Cut Finset
abbrev Requests := List Request
abbrev Reports := List Report
abbrev Parameters := ℕ × ℕ × ℕ
abbrev Result := List Edge × Reports

def remaining (q : Reports) := q.map Prod.fst
def fresh (q : Reports) := q.flatMap fun a => sent a.2.2
def logs (r : Requests) := r.flatMap Prod.snd
def demand (r : Requests) := (r.map pending).sum
def all (r : Requests) := r.flatMap support
def advance (a : Parameters) (r : Request) (u : Result) :=
  let q := offer (a,u.1) r
  (update u.1 q,q::u.2)
def batch (a : Stage) (r : Requests) := r.foldr (advance a.1) (a.2,[])

structure Admissible (V : Verts) (r : Requests) : Prop where
  legal : ∀ a ∈ r, Legal V a
  disjoint : (all r).Nodup

def Detail (n H : ℕ) (V : Verts) (E : Edges) (q : Report) :=
  bits q.2.1 = n ∧ ∃ F : Edges, ∃ r : Request,
    Offered V F H r q ∧ E ⊆ F ∧ ∀ e ∈ E, e ∉ channels (sent q.2.2)

def Advances (r : Request) (q : Report) :=
  Fills r.1 (q.1.1,sent q.2.2) ∧ q.1.2 = sent q.2.2 ++ r.2

structure Pass (n H : ℕ) (V : Verts) (l : List Edge) (r : Requests) (u : Result) : Prop where
  subset : u.1.Sublist l
  offered : ∀ q ∈ u.2, Detail n H V u.1.toFinset q
  advance : List.Forall₂ Advances r u.2
  paths : Single l.toFinset H (fresh u.2)
  free : u.1.toFinset = l.toFinset \ (channels (fresh u.2)).toFinset

variable {V : Verts} {E F : Edges} {p t : List Shipment} {l l' : List Edge}
  {H n z : ℕ} {r : Requests} {q : Reports} {a : Request} {b : Report} {u : Result}

theorem Single.inside (h : Single E H p) (e : Edge) (he : e ∈ channels p) : e ∈ E := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
  obtain ⟨s,hs,hp⟩ := List.mem_flatMap.mp hd
  exact (h.paths _ hs).1.mem _ hp

theorem Single.size (h : Single E H p) : (channels p).length ≤ H*p.length := by
  rw [channels,List.length_map,joined_length,mass]
  exact le_trans (List.sum_le_sum (g := fun _ => H) (fun _ hs => (h.paths _ hs).2))
    (by simp [mul_comm])

theorem Walk_sub {a b : ℕ} {d : Path} (h : Walk E a d b) (he : E ⊆ F) : Walk F a d b := by
  induction h with
  | nil => exact .nil
  | step _ hd ih => exact ih.step (he hd)

theorem channels_append (p t : List Shipment) :
    channels (p++t) = channels p ++ channels t := by simp [channels,joined]

theorem Single.combine (ht : Single E H t) (hp : Single (E \ (channels t).toFinset) H p) :
    Single E H (p++t) := by
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact ⟨Walk_sub (hp.paths _ ha).1 sdiff_subset,(hp.paths _ ha).2⟩
    · exact ht.paths _ ha
  · rw [channels_append]
    refine List.nodup_append.mpr ⟨hp.unique,ht.unique,?_⟩
    intro a ha b hb he
    subst b
    exact (mem_sdiff.mp (hp.inside _ ha)).2 (List.mem_toFinset.mpr hb)

theorem Detail.sub (h : Detail n H V E b) (he : F ⊆ E) : Detail n H V F b := by
  obtain ⟨hi,X,r,ha,hh,hb⟩ := h
  exact ⟨hi,X,r,ha,he.trans hh,fun _ hx => hb _ (he hx)⟩

theorem Detail.legal (h : Detail n H V E b) : Legal V b.1 := by
  obtain ⟨_,_,_,ha,_⟩ := h
  exact ha.legal

theorem Pass.cons (h : Pass n H V l r u) (hr : Legal V a)
    (g : Graph n V l) (hz : V.card ≤ z) :
    Pass n H V l (a::r) (Greedy.advance (n,H,z) a u) := by
  let y := offer ((n,H,z),u.1) a
  have hy : Offered V u.1.toFinset H a y := Greedy.offered (g.sub h.subset) hr hz H
  have hu : (update u.1 y).Sublist u.1 := List.filter_sublist
  have he : (update u.1 y).toFinset ⊆ u.1.toFinset :=
    fun _ hi => List.mem_toFinset.mpr (hu.subset (List.mem_toFinset.mp hi))
  change Pass n H V l (a::r) (update u.1 y,y::u.2)
  refine ⟨hu.trans h.subset,?_,.cons ⟨hy.fills,hy.log⟩ h.advance,?_,?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · refine ⟨rfl,_,a,hy,he,?_⟩
      intro e hm
      change e ∈ (update u.1 y).toFinset at hm
      rw [hy.update_eq] at hm
      exact fun hc => (mem_sdiff.mp hm).2 (List.mem_toFinset.mpr hc)
    · exact (h.offered q hq).sub he
  · apply Single.combine h.paths
    rw [← h.free]; exact hy.single
  · change (update u.1 y).toFinset = _ \ (channels (sent y.2.2 ++ fresh u.2)).toFinset
    rw [hy.update_eq,h.free,channels_append,List.toFinset_append]
    ext e
    simp only [mem_sdiff,mem_union,not_or]; tauto

theorem passed (g : Graph n V l) (hr : ∀ a ∈ r, Legal V a) (hz : V.card ≤ z) (H : ℕ) :
    Pass n H V l r (batch ((n,H,z),l) r) := by
  induction r with
  | nil =>
    refine ⟨List.Sublist.refl _,by simp [batch],.nil,⟨by simp [batch,fresh],by
      simp [batch,channels,fresh,joined]⟩,?_⟩
    simp [batch,fresh,channels,joined]
  | cons a r ih =>
    exact (ih fun _ ha => hr _ (List.mem_cons_of_mem _ ha)).cons (hr _ List.mem_cons_self) g hz

end WM.Route.Greedy
