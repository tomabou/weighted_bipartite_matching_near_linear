import WeightedMatching.Cut.Transport

/-! Adjacency and availability tables built from a list of
individually numbered channels. -/
namespace WM.Route.Greedy
open Trie Cut Finset

def darts (l : List Edge) : Path := l.flatMap fun e => [(e,true),(e,false)]
def entries (l : List Edge) := l.map fun e => (e.1,e)
def make (n H C : ℕ) (b : Bool) (l : List Edge) : Settings :=
  ((n,H,C,b),group n tail (darts l),table n (entries l))

structure Graph (n : ℕ) (V : Verts) (l : List Edge) : Prop where
  bounded : ∀ v ∈ V, v < 2^n
  nodup : l.Nodup
  fit : Bounded n Prod.fst l
  keyed : Keyed Prod.fst l
  closed : Closed V l.toFinset

variable {n H C : ℕ} {V U : Verts} {l r : List Edge} {b : Bool} {e : Edge} {d : Dart}
  {v : ℕ}

theorem Graph.sub (g : Graph n V l) (h : r.Sublist l) : Graph n V r :=
  ⟨g.bounded,h.nodup g.nodup,fun _ he => g.fit _ (h.subset he),
    fun _ he _ ha => g.keyed _ (h.subset he) _ (h.subset ha),
    fun _ he => g.closed _ (List.mem_toFinset.mpr (h.subset (List.mem_toFinset.mp he)))⟩

theorem mem_darts (d : Dart) (l : List Edge) : d ∈ darts l ↔ d.1 ∈ l := by
  obtain ⟨e,b⟩ := d
  cases b <;> simp [darts]

theorem length_darts (l : List Edge) : (darts l).length = 2*l.length := by
  induction l <;> simp [darts,Nat.mul_succ] at *; omega

theorem length_segment (l : List Edge) (v : ℕ) :
    (segment tail (darts l) v).length =
    (l.filter (fun e => decide (e.2.1 = v))).length +
    (l.filter (fun e => decide (e.2.2 = v))).length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    by_cases ha : e.2.1 = v <;> by_cases hb : e.2.2 = v <;>
      simp [segment,darts,tail,ha,hb] at * <;> omega

theorem Graph.src (g : Graph n V l) (d : Dart) (h : d.1 ∈ l) : tail d ∈ V := by
  obtain ⟨hu,hv⟩ := g.closed d.1 (List.mem_toFinset.mpr h)
  unfold tail; split <;> assumption

theorem Graph.rows (g : Graph n V l) (hv : v ∈ V) :
    row (make n H C b l) v = segment tail (darts l) v :=
  bucket_group (n := n) (fun _ hd => g.bounded _ (g.src _ ((mem_darts _ _).mp hd)))
    (g.bounded v hv)

theorem Graph.length (g : Graph n V l) (hv : v ∈ V) :
    (row (make n H C b l) v).length = degree l.toFinset v := by
  have he : ∀ k : Edge → ℕ, (l.filter fun e => decide (k e = v)).length =
      (l.toFinset.filter fun e => k e = v).card := by
    intro k
    rw [← List.toFinset_card_of_nodup (g.nodup.filter _),List.toFinset_filter]
    simp
  rw [g.rows hv,length_segment,he (fun e => e.2.1),he (fun e => e.2.2)]
  rfl

theorem Graph.live (g : Graph n V l) (hd : d.1 ∈ l) :
    live (make n H C b l) d := by
  have hh : get n (table n (entries l)) d.1.1 = some d.1 := by
    refine table_eq ?_ (List.mem_map.mpr ⟨d.1,hd,rfl⟩) ?_
    · intro a ha
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
      exact g.fit _ he
    · intro a ha he
      obtain ⟨e,hx,rfl⟩ := List.mem_map.mp ha
      exact (g.keyed d.1 hd _ hx he).symm
  simp [Route.live,make,bits,hh,same]

theorem Graph.layout (g : Graph n V l) (hc : 0 < C) (H : ℕ) (b : Bool) :
    Layout (make n H C b l) V l.toFinset := by
  refine ⟨hc,g.bounded,fun e he => g.fit e (List.mem_toFinset.mp he),
    fun _ he _ ha => g.keyed _ (List.mem_toFinset.mp he) _ (List.mem_toFinset.mp ha),
    fun d hd => g.src d (List.mem_toFinset.mp hd),?_,?_⟩
  · intro d hd
    rw [g.rows (g.src d (List.mem_toFinset.mp hd))]
    exact ⟨List.mem_filter.mpr ⟨(mem_darts _ _).mpr (List.mem_toFinset.mp hd),by simp⟩,
      g.live (List.mem_toFinset.mp hd)⟩
  · intro i hi d hd _
    rw [g.rows hi] at hd
    obtain ⟨ha,hb⟩ := List.mem_filter.mp hd
    exact ⟨List.mem_toFinset.mpr ((mem_darts _ _).mp ha),of_decide_eq_true hb⟩

theorem Graph.total (g : Graph n V l) :
    volume (degree l.toFinset) V = 2*l.length := by
  rw [← degree_sum,sum_const_nat (m := 2) (by
    intro e he
    obtain ⟨ha,hb⟩ := g.closed _ he
    simp [flag,ha,hb]),List.toFinset_card_of_nodup g.nodup,mul_comm]

theorem Graph.budget (g : Graph n V l) (t : Slots) (hs : V.card ≤ a) :
    Budget (make n H C b l) V t (a+2*l.length) := by
  refine ⟨fun v => degree l.toFinset v + 1,?_,fun v hv => ?_⟩
  · rw [sum_add_distrib,← volume,g.total]
    simp; omega
  · rw [g.length hv]; dsimp only; omega

end WM.Route.Greedy
