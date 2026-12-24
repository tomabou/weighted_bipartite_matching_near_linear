import WeightedMatching.Repair.Level

namespace WM.Route.Repair
open Cut Finset Tally Trie

abbrev Mesh := Rule × Settings × Slots × T ℕ
abbrev Scene := Mesh × Bag
def law (s : Scene) : Rule := s.1.1
def graph (s : Scene) := s.1.2.1
def reserve (s : Scene) := s.1.2.2.1
def weight (s : Scene) := s.1.2.2.2
def width (s : Scene) := bitsOf (law s)
def size (s : Scene) := s.2.1
def nodes (s : Scene) := keys (width s) s.2
def scale (s : Scene) (i : ℕ) := min (size s) (base (law s)^i)
def plan (s : Scene) : Transfer.Plan :=
  ((ratio (law s),radius (law s),size s / (16*turns (law s)*margin (law s))),
    graph s,weight s,nodes s)

structure SceneOK (s : Scene) (V : Verts) (E : Edges) (m : Mass) (g d : ℕ) : Prop where
  params : Rules (law s) g d
  total : Rep (width s) s.2 V m
  pos : 0 < volume m V
  small : 2*volume m V < 2^logOf (law s)
  layout : Layout (graph s) V E
  mode : erase (graph s) = false
  index : width s = bits (graph s)
  height : Route.height (graph s) = 2*radius (law s)
  cap : capacity (graph s) = Repair.cap (law s)
  positive : ∀ v ∈ V, 0 < m v
  degrees : Degrees V E m 1
  rows : ∀ v ∈ V, (row (graph s) v).length ≤ m v
  measure : ∀ v ∈ V, lookup (width s) (weight s) v 1 = m v
  slots : ∀ v ∈ V, free (graph s) (reserve s) v = m v

abbrev Answer := Level ⊕ List ℕ
def penalty (p : Rule) (d : ℕ) := 16*margin p*(turns p+1)*(demandAt p d+2)
def Fresh (s : Scene) (V : Verts) (E : Edges) (m γ : Mass) (j t : ℕ) (a : Level) :=
  Good (law s) V E m γ j a ∧ 8*margin (law s)*count a ≤ t
def Failure (p : Rule) (V : Verts) (E : Edges) (m : Mass) (d t : ℕ) (w : List ℕ) :=
  Scan.Found V E m (ratio p) w ∧ t ≤ penalty p d*volume m w.toFinset
def Result (s : Scene) (V : Verts) (E : Edges) (m γ : Mass) (d j t : ℕ) (o : Answer) :=
  o.elim (Fresh s V E m γ j t) (Failure (law s) V E m d t)

def deposit (n : ℕ) (a : Journal.Log) (q : Source) (y : Walks) : Level :=
  (Journal.store n a y,accumulate n Tally.zero q)

variable {s : Scene} {p : Rule} {V U : Verts} {E : Edges} {m γ r : Mass} {a : Level}
  {g d j i b c k : ℕ} {q : Source} {l y : Walks}

theorem SceneOK.size (h : SceneOK s V E m g d) : Repair.size s = volume m V := h.total.size
theorem SceneOK.positiveSize (h : SceneOK s V E m g d) : 1 ≤ Repair.size s := h.size ▸ h.pos
theorem SceneOK.fit (h : SceneOK s V E m g d) : Journal.Fit (width s) E := by
  rw [h.index]; exact ⟨h.layout.edge,h.layout.unique⟩

theorem SceneOK.range (h : SceneOK s V E m g d) :
    Range V E m 1 (ratio (law s)) (logOf (law s)) (radius (law s)) := by
  refine ⟨h.degrees,by decide,h.params.ratio,?_,by rw [mul_one]; exact h.params.reach⟩
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) h.small

theorem SceneOK.scale_pos (h : SceneOK s V E m g d) (i : ℕ) : 0 < scale s i :=
  lt_min h.positiveSize (pow_pos h.params.positive _)
theorem SceneOK.scale_top (h : SceneOK s V E m g d) : scale s d = Repair.size s :=
  min_eq_left (h.size.le.trans (h.range.bound.le.trans h.params.power))
theorem SceneOK.scale_succ (h : SceneOK s V E m g d) (i : ℕ) : scale s (i+1) ≤ base (law s)*scale s i := by
  unfold scale
  rw [pow_succ']
  rcases le_total (Repair.size s) (base (law s)^i) with he|he
  · rw [min_eq_left he]; exact (min_le_left _ _).trans (Nat.le_mul_of_pos_left _ h.params.positive)
  · rw [min_eq_right he]; exact min_le_right _ _

theorem SceneOK.points (h : SceneOK s V E m g d) : Transfer.vertices (plan s) = V :=
  (h.total.keys h.positive).2
theorem SceneOK.top (h : SceneOK s V E m g d) :
    Transfer.Valid (law s).1 (plan s) E m g (logOf (law s)) := by
  constructor
  · constructor
    · rw [h.points]; exact h.layout
    · exact h.mode
    · rw [h.points]; exact h.positive
    · rw [h.points]; exact h.rows
    · rw [h.points]
      change ∀ v ∈ V, lookup (bits (graph s)) (weight s) v 1 = m v
      rw [← h.index]; exact h.measure
    · exact (h.total.keys h.positive).1
    · rw [h.points]; exact h.range
    · change radius (law s)+radius (law s) ≤ Route.height (graph s)
      rw [h.height,two_mul]
    · change _ ≤ capacity (graph s); rw [h.cap]; exact h.params.cap
  · exact h.params.game
  · exact h.index
  · rw [h.points]; exact h.pos
  · rw [h.points]; exact h.small
  · rw [h.points]; exact h.small.le.trans h.params.size

theorem Certificate.perm (h : Certificate V E m γ b k c r l) (hy : y.Perm l) :
    Certificate V E m γ b k c r y := by
  refine ⟨h.inside.sub hy.subset,
    ⟨fun _ ha => h.paths.walk _ (hy.subset ha),fun e => ?_⟩,fun v hv => ?_,fun S hs hl => ?_⟩
  · rw [joined,crossing_perm (hy.flatMap_right steps)]; exact h.paths.load _
  · rw [degree_perm hy]; exact h.bound _ hv
  · rw [boundary_perm hy]; exact h.cut _ hs hl

theorem saved {a : Journal.Log} {u : Journal.Paths} {c' : ℕ}
    (h : SceneOK s V E m g d) (hj : j ≤ d)
    (ha : Journal.Valid (width s) E c a u) (hy : Routes E y c')
    (hc : c+c' = loadAt (law s) j) (hn : a.1.1 + y.length ≤ limit (law s) j)
    (hq : Within V q) (hh : Certificate V E m γ (degreeAt (law s) j) (lossAt (law s) j)
      (loadAt (law s) j) (freq q) (Journal.paths u ++ y)) :
    Good (law s) V E m γ j (deposit (width s) a q y) ∧ count (deposit (width s) a q y) = q.length := by
  obtain ⟨l,hl,he⟩ := ha.store h.fit (hn.trans (h.params.store hj)) hy
  rw [hc] at hl
  have ht := rep_zero h.total.fit
  refine ⟨⟨freq q,l,(ht.accumulate hq).ext (by intros; simp [combined]),hl,hh.perm ?_,?_⟩,?_⟩
  · rw [he]
    exact (List.reverse_perm y |>.append_right _).trans List.perm_append_comm
  · simp only [deposit,Journal.store_count]; exact hn
  · exact (ht.accumulate_size hq).trans (Nat.zero_add _)

theorem large {t u : ℕ} (hp : Rules p g d) (ht : t/(16*turns p*margin p) < 2*u) :
    t ≤ penalty p d*u := by
  have hm := hp.margin_pos
  have hq := turns_pos p
  have he := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 16*turns p*margin p)).mp ht
  unfold penalty
  ring_nf at *; omega

end WM.Route.Repair
