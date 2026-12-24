import WeightedMatching.Flow.Local

/-! The transpose of the lift is represented by a root charge, the
charges on isolated vertices, and one difference per active node. -/
namespace WM.Flow
open Scale Finset Node
open Atlas (Chart high low)
open Layer (SetE)
open Save (amount)
open Lift (Diagram)
noncomputable section
variable {C : Chart} {v u : ℕ} {g : Save.Gains}

theorem outside (h : C.Sound) (F : SetE) (b : Vec ℕ) (r : ℝ) (q : Vec ℕ)
    (hv : v ∉ C.B.X) (hs : v<2^C.n) : (C.diagram F b r).up q v=q v := by
  have he := h.path q v
  rw [Chart.leaf,if_pos hs] at he
  rw [he]
  rw [Diagram.up]
  refine congrArg (q C.top+·) (sum_congr (s₁:=C.nodes) rfl fun u hu => ?_)
  exact congrArg (C.diff q u*·) (h.coincide (Atlas.in_grid.mp hu) (Or.inr hv) _).symm

theorem inside (h : C.Sound) (F : SetE) (b : Vec ℕ) (r : ℝ) (hu : u ∈ C.nodes) :
    ∑ v ∈ C.B.X, (C.diagram F b r).saved u v * Gain.price C.n C.a.g v=formula C u := by
  have hi := Atlas.in_grid.mp hu
  rw [stored h hu]
  refine Eq.trans (sum_congr rfl (fun v hv => congrArg (· * Gain.price C.n C.a.g v)
    (h.saved_eq hv (high C.n u) (low C.n u)))) ?_
  exact dot_indicator (Chart.past_sub h hi _) _

theorem transpose (h : C.Sound) (F : SetE) (b : Vec ℕ) (r : ℝ) :
    (C.diagram F b r).transpose (gain C.n C.a.g)=expression C := by
  funext q
  have hs : C.B.X ⊆ range (2^C.n) := fun _ hm => mem_range.mpr (h.vertices _ hm)
  rw [Diagram.transpose,gain,dot,← sum_sdiff hs,expression,base,add_assoc]
  congr 1
  · refine sum_congr rfl fun v hv => ?_
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hv
    rw [outside h F b r q hn (mem_range.mp hl)]
  simp only [Diagram.up,add_mul,sum_add_distrib,amount,← mul_sum,sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr (s₁:=C.nodes) rfl fun u hu => ?_
  rw [stored_diff,← inside h F b r hu,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc .. 

theorem Carries.eq (hc : Carries C g) (h : C.Sound) (F : SetE) (b : Vec ℕ) (r : ℝ) :
    gain (Atlas.next C.n) g=(C.diagram F b r).transpose (gain C.n C.a.g) :=
  hc.trans (transpose h F b r).symm

theorem initial (B : Layer.Base) (D n k : ℕ) (g : Save.Gains) (vs : List ℕ) :
    expression (Atlas.chart B D n k (Track.Scene.initial B g) (Canopy.seed vs)) =
      base n B.X g (Atlas.root (Canopy.height D) n) := by
  funext q; rw [expression, sum_eq_zero, add_zero]; rfl
  intro u _
  unfold term row record datum
  simp only [(Node.initial B n k D g vs u).2.1,mul_zero]

end
end WM.Flow
