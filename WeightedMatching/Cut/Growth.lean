import WeightedMatching.Cut.Graph

/-! A single discrete doubling argument for §10.1 and §11.2. -/
namespace WM.Route.Cut
open Finset
abbrev Rank := ℕ → ℕ
def layer (V : Verts) (d : Rank) (j : ℕ) := V.filter fun v => d v ≤ j

theorem multiply (x : ℕ → ℕ) (h : Monotone x) (q k : ℕ) (hq : 0 < q)
    (hg : ∀ i < q*k, x i + q*x i ≤ q*x (i+1)) :
    2^k*x 0 ≤ x (q*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm := ih fun i hi => hg i (by rw [Nat.mul_succ]; omega)
    rw [Nat.mul_succ] at hg ⊢
    have ha : ∀ j ≤ q, j*x (q*k)+q*x (q*k) ≤ q*x (q*k+j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih' =>
        intro hj
        have := ih' (by omega)
        have := hg (q*k+j) (by omega)
        have := h (Nat.le_add_right (q*k) j)
        rw [Nat.succ_mul,← Nat.add_assoc]
        omega
    have hh := Nat.le_of_mul_le_mul_left
      (a := x (q*k)+x (q*k)) (b := x (q*k+q)) (by rw [mul_add]; exact ha q le_rfl) hq
    rw [pow_succ',mul_assoc,two_mul]
    omega

variable {d : Rank} {V : Verts} {j k : ℕ}

theorem layer_mono (V : Verts) (d : Rank) : Monotone (layer V d) :=
  fun _ _ h _ hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.trans h⟩

theorem layer_sub (V : Verts) (d : Rank) (j : ℕ) : layer V d j ⊆ V := filter_subset _ _

theorem layer_disjoint {d' : Rank}
    (h : ∀ v ∈ V, j+k < d v+d' v) :
    Disjoint (layer V d j) (layer V d' k) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨ha,hb⟩ := mem_filter.mp hv
  exact (h _ ha).not_ge (add_le_add hb (mem_filter.mp hw).2)

theorem layer_pos (m : Mass) (hp : ∀ v ∈ V, 0 < m v) (h : (layer V d 0).Nonempty) :
    0 < volume m (layer V d 0) := volume_pos hp (layer_sub _ _ _) h

end WM.Route.Cut
