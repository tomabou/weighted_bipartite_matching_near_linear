import WeightedMatching.Transfer.Slots

namespace WM.Route.Transfer
open Trie Cut Finset
open Game (Site Split)

abbrev Network := Settings × T ℕ × List ℕ
abbrev Plan := (ℕ × ℕ × ℕ) × Network
abbrev Result := (Source × Source × List Shipment) ⊕ List ℕ
def config (d : Plan) := d.2.1
def points (d : Plan) := d.2.2.2
def vertices (d : Plan) := (points d).toFinset
def bound (d : Plan) := d.1.1
def radius (d : Plan) := d.1.2.1
def tolerance (d : Plan) := d.1.2.2

def inspect (d : Plan) (s : State) : Scan.Input :=
  (Scan.pack (config d) s d.2.2.1 (points d) (gather (config d) (points d)),bound d,radius d)

def decideResult (d : Plan) (q : State × List Shipment) : Result :=
  if decide ((lost q.1).length ≤ tolerance d) then
    .inl (lost q.1,collect (config d) (room q.1) (points d),q.2)
  else .inr (Scan.both (inspect d q.1))

def send (d : Plan) (l r : Source) :=
  route (config d,2*l.length,l,arrange (config d) r)
def search (d : Plan) (l r : Source) := decideResult d (send d l r)

structure Setup (d : Plan) (E : Edges) (m : Mass) (k : ℕ) : Prop where
  layout : Layout (config d) (vertices d) E
  mode : erase (config d) = false
  positive : ∀ v ∈ vertices d, 0 < m v
  rows : ∀ v ∈ vertices d, (row (config d) v).length ≤ m v
  measure : ∀ v ∈ vertices d, lookup (bits (config d)) d.2.2.1 v 1 = m v
  nodup : (points d).Nodup
  range : Range (vertices d) E m 1 (bound d) k (radius d)
  length : radius d+radius d ≤ height (config d)
  cap : 2*bound d*2 ≤ capacity (config d)

structure Offered (V : Verts) (m : Mass) (l : Source) : Prop where
  inside : Within V l
  size : l.length = volume m V
  supply : Dominated V m 2 (freq l)

structure Sent (d : Plan) (E : Edges) (l r : Source) (y : Source × Source × List Shipment) : Prop where
  left : (y.1 ++ y.2.2.map startOf).Perm l
  right : (y.2.1 ++ y.2.2.map endOf).Perm r
  lost : y.1.length ≤ tolerance d
  routes : Routes E y.2.2 (capacity (config d))
  size : mass y.2.2 ≤ height (config d)*l.length

def Failure (d : Plan) (E : Edges) (m : Mass) (u : List ℕ) :=
  Scan.Found (vertices d) E m (bound d) u ∧ tolerance d < 2*volume m u.toFinset

def Answer (d : Plan) (E : Edges) (m : Mass) (l r : Source) (o : Result) :=
  o.elim (Sent d E l r) (Failure d E m)

variable {d : Plan} {E : Edges} {m : Mass} {k : ℕ} {l r : Source}
  {q : State × List Shipment}

theorem Setup.scan (g : Setup d E m k) (s : State) :
    Scan.Complete (vertices d) E m (inspect d s).1 := by
  obtain ⟨hn,hs,hf⟩ := gathered g.layout (u := points d) Subset.rfl
  exact ⟨⟨g.layout.ends,g.nodup,hn,Subset.rfl,hs,g.measure⟩,rfl,Subset.antisymm hs
    (fun _ he => hf _ he (.inl (g.layout.ends _ he).1))⟩

theorem Setup.length_le (g : Setup d E m k) : (points d).length ≤ volume m (vertices d) := by
  rw [← List.toFinset_card_of_nodup g.nodup,← volume_unit]
  exact sum_le_sum fun v hv => g.positive _ hv

theorem Setup.rows_le (g : Setup d E m k) :
    (listRows (config d) (points d)).length ≤ volume m (vertices d) := by
  rw [listRows,flat_length,← List.sum_toFinset _ g.nodup]
  exact sum_le_sum g.rows

theorem Setup.edges_le (g : Setup d E m k) :
    (gather (config d) (points d)).length ≤ volume m (vertices d) := by
  have hi : Bounded (bits (config d)) Prod.fst (extract (config d) (points d)) := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨hh,hl⟩ := List.mem_filter.mp ha
    obtain ⟨v,hv,hr⟩ := List.mem_flatMap.mp hh
    exact g.layout.edge _ (g.layout.incident _ (List.mem_toFinset.mpr hv) _ hr hl).1
  apply (unique_sub hi).length_le.trans
  rw [extract,List.length_map]
  exact (List.length_filter_le _ _).trans g.rows_le

theorem Setup.budget (g : Setup d E m k) (hl : Offered (vertices d) m l) (t : Slots) :
    Budget (config d) (vertices d) t (2*l.length) := by
  refine ⟨fun v => 2*m v,by rw [← mul_sum,hl.size]; exact le_rfl,?_⟩
  intro v hv
  have := g.rows v hv
  have := g.positive v hv
  dsimp only; omega

theorem Setup.transit (g : Setup d E m k) (hl : Offered (vertices d) m l) (r : Source) :
    Routed (config d) (vertices d) E l (arrange (config d) r) (send d l r).1 (send d l r).2 :=
  routed g.layout hl.inside (g.budget hl _)

theorem Setup.proof (g : Setup d E m k)
    (hl : Offered (vertices d) m l) (hr : Offered (vertices d) m r)
    (h : Routed (config d) (vertices d) E l (arrange (config d) r) q.1 q.2) :
    Answer d E m l r (decideResult d q) := by
  simp only [decideResult,decide_eq_true_eq]
  split
  · next hz =>
    refine ⟨h.marginals.1,collected g.layout g.nodup hr.inside h,hz,h.paths.routes,?_⟩
    exact h.paths.total.trans (Nat.mul_le_mul_left _ h.sent_le)
  · next hz =>
    have ht := fun {v} => free_arrange (v := v) g.layout hr.inside
    have hh : l.length = volume (free (config d) (arrange (config d) r)) (vertices d) := by
      rw [volume,sum_congr rfl (fun _ hv => ht hv),← volume,freq_total hr.inside,hl.size,hr.size]
    have hd := residual_cut h.ok g.layout g.mode hl.inside h.done hh.le hl.supply
      (fun v hv => by rw [ht hv]; exact hr.supply v hv) g.cap g.range g.length
      (Nat.zero_lt_of_lt (lt_of_not_ge hz))
    have hu := (lt_of_not_ge hz).trans_le (hd.2 0)
    obtain ⟨hf,hs,_⟩ := Scan.search_both (g.scan q.1) hd.1
      (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hu))
    rw [Machine.Code.value] at hf hs
    exact ⟨hf,hu.trans_le (Nat.mul_le_mul_left _ (volume_mono _ hs))⟩

theorem Setup.answer (g : Setup d E m k)
    (hl : Offered (vertices d) m l) (hr : Offered (vertices d) m r) :
    Answer d E m l r (search d l r) :=
  g.proof hl hr (g.transit hl r)

end WM.Route.Transfer
