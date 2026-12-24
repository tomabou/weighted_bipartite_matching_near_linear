import WeightedMatching.Greedy.Theorem

/-! Requests, responses and cut counts without edge identifiers.
A response is an oriented matching, its first ends in the requested
first half. The order of the edges is arbitrary. -/
namespace WM.Route.Game
open Greedy (Pair)
open Finset
abbrev Link := ℕ × ℕ
abbrev Links := List Link
def ends (m : Links) := m.map Prod.fst ++ m.map Prod.snd
def cross (A : Verts) (e : Link) := decide (e.1 ∈ A) != decide (e.2 ∈ A)
def cost (m : Links) (A : Verts) := (m.filter (cross A)).length

structure Split (V : Verts) (p : Pair) : Prop where
  same : p.1.length = p.2.length
  nodup : (p.1++p.2).Nodup
  all : (p.1++p.2).toFinset = V

structure Response (p : Pair) (m : Links) : Prop where
  left : (m.map Prod.fst).Perm p.1
  right : (m.map Prod.snd).Perm p.2

structure Covers (V : Verts) (m : Links) : Prop where
  nodup : (ends m).Nodup
  all : (ends m).toFinset = V

def Inside (V : Verts) (m : Links) := ∀ e ∈ m, e.1 ∈ V ∧ e.2 ∈ V

variable {V A B : Verts} {p : Pair} {l m : Links} {e : Link} {v : ℕ}

theorem Split.mem (h : Split V p) (v : ℕ) : v ∈ V ↔ v ∈ p.1 ∨ v ∈ p.2 := by
  rw [← h.all,List.mem_toFinset,List.mem_append]

theorem Split.disjoint (h : Split V p) : Disjoint p.1.toFinset p.2.toFinset := by
  exact Finset.disjoint_left.mpr fun v hv hw => (List.nodup_append.mp h.nodup).2.2 v
    (List.mem_toFinset.mp hv) v (List.mem_toFinset.mp hw) rfl

theorem Split.length (h : Split V p) : p.1.length + p.2.length = V.card := by
  rw [← h.all,List.toFinset_card_of_nodup h.nodup,List.length_append]

theorem Response.mem (h : Response p m) (he : e ∈ m) : e.1 ∈ p.1 ∧ e.2 ∈ p.2 :=
  ⟨h.left.mem_iff.mp (List.mem_map.mpr ⟨e,he,rfl⟩),
    h.right.mem_iff.mp (List.mem_map.mpr ⟨e,he,rfl⟩)⟩

theorem Response.cover (h : Response p m) (hp : Split V p) : Covers V m :=
  ⟨(h.left.append h.right).nodup_iff.mpr hp.nodup,
    (List.toFinset_eq_of_perm _ _ (h.left.append h.right)).trans hp.all⟩

theorem Covers.mem (h : Covers V m) (v : ℕ) :
    v ∈ V ↔ ∃ e ∈ m, v = e.1 ∨ v = e.2 := by
  rw [← h.all,List.mem_toFinset,ends,List.mem_append,List.mem_map,List.mem_map]
  constructor
  · rintro (⟨a,ha,he⟩ | ⟨a,ha,he⟩)
    · exact ⟨a,ha,.inl he.symm⟩
    · exact ⟨a,ha,.inr he.symm⟩
  · rintro ⟨a,ha,he|he⟩
    · exact .inl ⟨a,ha,he.symm⟩
    · exact .inr ⟨a,ha,he.symm⟩

theorem Covers.inside (h : Covers V m) : Inside V m :=
  fun e he => ⟨(h.mem _).mpr ⟨e,he,.inl rfl⟩,(h.mem _).mpr ⟨e,he,.inr rfl⟩⟩

theorem Covers.length (h : Covers V m) : 2*m.length = V.card := by
  rw [← h.all,List.toFinset_card_of_nodup h.nodup,ends,List.length_append,
    List.length_map,List.length_map,two_mul]

theorem Covers.sum {M : Type} [AddCommMonoid M] (h : Covers V m) (f : ℕ → M) :
    (∑ v ∈ V, f v) = (m.map fun e => f e.1 + f e.2).sum := by
  rw [← h.all,List.sum_toFinset _ h.nodup,ends,List.map_append,List.sum_append,
    List.map_map,List.map_map,List.sum_map_add]
  rfl

theorem cost_cons (a : Link) (l : Links) (A : Verts) :
    cost (a::l) A = (if cross A a then 1 else 0)+cost l A := by
  by_cases ha : cross A a <;> simp [cost,ha,add_comm]

theorem cost_append (l m : Links) (A : Verts) : cost (l++m) A = cost l A+cost m A := by
  simp [cost]

theorem cost_perm (h : l.Perm m) (A : Verts) : cost l A = cost m A := (h.filter _).length_eq

theorem cost_cast (l : Links) (A : Verts) :
    (cost l A:ℝ) = (l.map fun e => if cross A e then (1:ℝ) else 0).sum := by
  induction l with
  | nil => simp [cost]
  | cons a l ih =>
    rw [cost_cons,List.map_cons,List.sum_cons,Nat.cast_add,ih]; split <;> simp

theorem cost_compl (h : Inside V m) (A : Verts) :
    cost m (V \ A) = cost m A := by
  apply congrArg List.length
  apply List.filter_congr
  intro e he
  obtain ⟨hx,hy⟩ := h _ he
  by_cases ha : e.1 ∈ A <;> by_cases hb : e.2 ∈ A <;> simp [cross,hx,hy,ha,hb]

end WM.Route.Game
