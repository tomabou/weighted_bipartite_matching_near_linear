import WeightedMatching.Cut.Transport
import WeightedMatching.Sequence

/-! Search for a sparse layer by individual index comparisons,
reading each mass and label separately. A local scan needs only
vertices and edges incident to an eligible layer. -/
namespace WM.Route.Cut.Scan
open Finset Trie

abbrev Data := Settings × Rows × T ℕ
abbrev Pack := Data × List ℕ × List Edge
abbrev Input := Pack × ℕ × ℕ
abbrev Query := Input × Bool
abbrev Probe := Query × ℕ

def mass (p : Data) (i : ℕ) := lookup (bits p.1) p.2.2 i 1
def rank (p : Data) (o : Bool) (i : ℕ) :=
  let a := ht p.1 p.2.1 i
  if o then height p.1+1-a else a
def check (q : Probe) (i : ℕ) := decide (rank q.1.1.1.1 q.1.2 i ≤ q.2)
def vertices (q : Probe) := q.1.1.1.2.1.filter (check q)
def crossing (q : Probe) (e : Edge) :=
  (check q e.2.1 && !check q e.2.2) || (!check q e.2.1 && check q e.2.2)
def count (q : Probe) := (q.1.1.1.2.2.filter (crossing q)).length
def size (p : Data) (a : List ℕ) := (a.map (mass p)).sum
def weight (q : Probe) := size q.1.1.1.1 (vertices q)
def good (q : Probe) := decide (q.1.1.2.1 * count q ≤ weight q)
def first (q : Query) := ((List.range q.1.2.2).find? (fun j => good (q,j))).getD 0
def run (q : Query) := vertices (q,first q)
def direction (p : Input) :=
  let w := weight ((p,true),p.2.2)
  decide (w+w ≤ size p.1.1 p.1.2.1)
def both (p : Input) := run (p,direction p)

structure Cover (V : Verts) (E : Edges) (m : Mass) (p : Pack) : Prop where
  closed : Closed V E
  vertices : p.2.1.Nodup
  edges : p.2.2.Nodup
  vsub : p.2.1.toFinset ⊆ V
  esub : p.2.2.toFinset ⊆ E
  measure : ∀ v ∈ V, mass p.1 v = m v

structure Covers (V : Verts) (E : Edges) (m : Mass) (d : Rank) (q : Query) : Prop extends
    Cover V E m q.1.1 where
  labels : ∀ v ∈ V, rank q.1.1.1 q.2 v = d v
  all : layer V d q.1.2.2 ⊆ q.1.1.2.1.toFinset
  incident : ∀ e ∈ E, e.2.1 ∈ layer V d q.1.2.2 ∨ e.2.2 ∈ layer V d q.1.2.2 →
    e ∈ q.1.1.2.2.toFinset

structure Found (V : Verts) (E : Edges) (m : Mass) (b : ℕ) (l : List ℕ) : Prop where
  nodup : l.Nodup
  sub : l.toFinset ⊆ V
  nonempty : 0 < volume m l.toFinset
  light : 2*volume m l.toFinset ≤ volume m V
  sparse : Sparse E m b l.toFinset

variable {V : Verts} {E : Edges} {m : Mass} {p : Pack} {q : Query} {x : Input}
  {d : Rank} {o : Bool} {j b R : ℕ}

theorem size_eq {a : List ℕ} {u : Data} (hn : a.Nodup) (ha : a.toFinset ⊆ V)
    (hm : ∀ v ∈ V, mass u v = m v) : size u a = volume m a.toFinset := by
  rw [size,← List.sum_toFinset _ hn]
  exact sum_congr rfl fun v hv => hm _ (ha hv)

theorem Covers.check_eq (h : Covers V E m d q) (j : ℕ) (v : ℕ) (hv : v ∈ V) :
    check (q,j) v = decide (v ∈ layer V d j) := by
  simp [check,layer,h.labels v hv,hv]

theorem Covers.vertices_eq (h : Covers V E m d q) (hj : j ≤ q.1.2.2) :
    (vertices (q,j)).toFinset = layer V d j := by
  rw [vertices,List.toFinset_filter]
  ext v
  simp only [mem_filter]
  constructor
  · rintro ⟨hv,hv'⟩
    rw [h.check_eq j v (h.vsub hv)] at hv'
    exact of_decide_eq_true hv'
  · intro hv
    refine ⟨h.all (layer_mono V d hj hv),?_⟩
    rw [h.check_eq j v (layer_sub V d j hv)]
    exact decide_eq_true hv

theorem Covers.weight_eq (h : Covers V E m d q) (hj : j ≤ q.1.2.2) :
    weight (q,j) = volume m (layer V d j) := by
  rw [weight,size_eq (a := vertices (q,j)) (h.vertices.filter _) (V := V) (by
    rw [h.vertices_eq hj]
    exact layer_sub _ _ _) h.measure,h.vertices_eq hj]

theorem Covers.crossing_eq (h : Covers V E m d q) (j : ℕ) (e : Edge) (he : e ∈ E) :
    crossing (q,j) e = across (layer V d j) e := by
  obtain ⟨ha,hb⟩ := h.closed _ he
  rw [crossing,h.check_eq _ _ ha,h.check_eq _ _ hb,across]
  cases decide (e.2.1 ∈ layer V d j) <;> cases decide (e.2.2 ∈ layer V d j) <;> rfl

theorem Covers.count_eq (h : Covers V E m d q) (hj : j ≤ q.1.2.2) :
    count (q,j) = cut E (layer V d j) := by
  rw [count,← List.toFinset_card_of_nodup (h.edges.filter _),List.toFinset_filter,cut,border]
  congr 1
  ext e
  simp only [mem_filter]
  constructor
  · rintro ⟨he,hc⟩
    exact ⟨h.esub he,(h.crossing_eq j e (h.esub he)) ▸ hc⟩
  · rintro ⟨he,hc⟩
    rw [h.crossing_eq j e he]
    refine ⟨h.incident _ he ?_,hc⟩
    by_cases ha : e.2.1 ∈ layer V d j
    · exact .inl (layer_mono _ _ hj ha)
    · have hb : e.2.2 ∈ layer V d j := by simpa [across,ha] using hc
      exact .inr (layer_mono _ _ hj hb)

theorem Covers.good_iff (h : Covers V E m d q) (hj : j ≤ q.1.2.2) :
    good (q,j) ↔ Sparse E m q.1.2.1 (layer V d j) := by
  rw [good,decide_eq_true_eq,h.count_eq hj,h.weight_eq hj]; rfl

theorem Covers.probe (h : Covers V E m d q) (hc : Candidate V E m q.1.2.1 q.1.2.2 d) :
    first q < q.1.2.2 ∧ Sparse E m q.1.2.1 (layer V d (first q)) := by
  unfold first
  cases he : (List.range q.1.2.2).find? (fun j => good (q,j)) with
  | none =>
    obtain ⟨i,hi,hh⟩ := hc.some
    exact False.elim ((List.find?_eq_none.mp he) i (List.mem_range.mpr hi)
      ((h.good_iff hi.le).mpr hh.le))
  | some j =>
    have hj := List.mem_range.mp (List.mem_of_find?_eq_some he)
    exact ⟨hj,(h.good_iff hj.le).mp (List.find?_some (p := fun i => good (q,i)) he)⟩

theorem Covers.found (h : Covers V E m d q) (hc : Candidate V E m q.1.2.1 q.1.2.2 d)
    (h0 : 0 < volume m (layer V d 0)) :
    Found V E m q.1.2.1 (run q) ∧ layer V d 0 ⊆ (run q).toFinset := by
  obtain ⟨hj,hh⟩ := h.probe hc
  have hn : (run q).Nodup := h.vertices.filter _
  have he := h.vertices_eq hj.le
  have hm := layer_mono V d (Nat.zero_le (first q))
  refine ⟨⟨hn,?_,?_,?_,?_⟩,?_⟩ <;> rw [run,he]
  · exact layer_sub _ _ _
  · exact h0.trans_le (volume_mono _ hm)
  · exact hc.smaller hj.le
  · exact hh
  · exact hm

end WM.Route.Cut.Scan
