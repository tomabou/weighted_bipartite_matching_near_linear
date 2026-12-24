import WeightedMatching.Atlas.Links
namespace WM.Atlas.Chart
open Route.Refine Finset Scale
open Layer (Arc SetE L R)
noncomputable section

variable {C : Chart} {i : ℕ} {F : SetE} {b : Vec ℕ}
theorem mass (hs : C.Marked F) : Save.total (C.a.H ∪ F)=Save.total C.a.H+Save.total F := sum_union hs.disj
theorem mass_eq (C : Chart) (F : SetE) (b : Vec ℕ) :
    Save.total (C.children F b)=Save.total C.links+Save.total F := by
  rw [children,Save.total,sum_union (copy_disjoint ..),sum_image (copy_inj b).injOn]
  rfl
namespace Sound
variable (h : C.Sound)
include h

theorem links_eq : Save.total C.links=∑ u ∈ C.nodes, C.atNode C.t u := by
  rw [Save.total,links,sum_image C.arc_inj.injOn]
  change ∑ u ∈ C.tree, C.atNode C.t u=_
  apply sum_subset (filter_subset ..)
  intro u hu ht
  exact le_antisymm (le_of_not_gt fun hp => ht (mem_tree.mpr ⟨hu,hp⟩))
    (h.t_nonneg (in_grid.mp hu) _)

theorem cap_sum (hi : i<C.h) :
    ∑ j ∈ range (2^C.n), C.capacity i j ≤ 2*Save.total C.a.H := by
  have hs : Route.Refine.names C.B.X (C.here i) ⊆ range (2^C.n) :=
    fun j hj => mem_range.mpr (h.names _ hi _ hj)
  have hl := Tower.load_sum ((Layer.active_sub C.a.H (C.here i)).trans h.sub)
    (C.here i) (fun _ => 1)
  simp only [mul_one,one_add_one_eq_two] at hl
  have hu : ∑ j ∈ Route.Refine.names C.B.X (C.here i), C.capacity i j=
      ∑ e ∈ Layer.active C.a.H (C.here i), e.2*2 := by
    rw [← hl]
    exact sum_congr rfl fun j _ => (Tower.weight_eq h.sub _ _).symm
  rw [← sum_subset (f:=C.capacity i) hs (fun _ _ hj => Partition.cut_out hj),hu,Save.total,mul_sum]
  simp_rw [mul_comm (2:ℝ)]
  exact sum_le_sum_of_subset_of_nonneg (Layer.active_sub ..) fun e he _ =>
    mul_nonneg (C.B.pos _ (h.sub he)).le (by norm_num)

theorem weight_sum : Save.total C.links ≤ 4*C.h*Save.total C.a.H := by
  rw [h.links_eq,nodes,grid_sum]
  apply le_trans (b:=∑ _i ∈ range C.h, 4*Save.total C.a.H)
  · apply sum_le_sum
    intro i hi
    have hh := mem_range.mp hi
    apply le_trans (b:=2*∑ j ∈ range (2^C.n), C.capacity i j)
    · rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      change C.atNode C.t (C.key i j) ≤ _
      rw [at_key (mem_range.mp hj)]; exact h.t_le hh _
    linarith [h.cap_sum hh]
  · rw [sum_const,card_range,nsmul_eq_mul]; exact le_of_eq (by ring)
theorem bound (hf : C.Marked F) (b : Vec ℕ) :
    Save.total (C.children F b) ≤ (4*C.h+1)*Save.total (C.a.H ∪ F) := by
  rw [mass_eq,mass hf]
  have ht : 0 ≤ Save.total F := sum_nonneg fun _ he => (hf.pos _ he).le
  have hh := Save.total_nonneg h.sub
  have hl := mul_nonneg (Nat.cast_nonneg (α:=ℝ) C.h) ht
  linarith [h.weight_sum]
end Sound
end
end WM.Atlas.Chart
