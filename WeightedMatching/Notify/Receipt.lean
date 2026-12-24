import WeightedMatching.Notify.Frame
namespace WM.Notify
open Route.Refine Finset Machine Machine.Code
open Layer (Base)
open Canopy (height Ladder Stack Device)
open Track (Scene)
open Atlas (Chart chart grid high low)
noncomputable section

def gather (D n : ℕ) (x : Device) := build (height D) n x.2.2
namespace P
def gather (D : ℕ) : Code ℝ (fun a : ℕ × Device => Notify.gather D a.1 a.2) :=
  (((nat (height D)).pair arg.fst).pair arg.snd.snd.snd).seq build
theorem gather_time (B : Base) (D n : ℕ) (x : Device) :
    (gather D).time (n,x) ≤
      5200*(height D+n+1)*(Canopy.size B (height D) x.2.2+height D+1) := by
  have := build_time B (height D) n x.2.2
  unfold gather; scalar_time; rw [nat_time]; ring_nf at *; omega
end P

structure Receipt (B : Base) (D n k : ℕ) (a : Scene) (p : Ladder) (d : Scene) (q : Ladder)
    (y : Device) (l : Log) : Prop where
  frame : Frame (chart B D n k a p) (chart B D n k d q) l
  dense : cost B l ≤ 3*Canopy.size B (height D) y.2.2
  sparse : l.2.2.length ≤ Canopy.small (height D) y.2.2

variable {B : Base} {D n k N v t w time : ℕ} {x y : Device} {a d : Scene} {p q : Ladder}
  {vs : List ℕ} {g : Save.Gains}
theorem receive (hx : Canopy.Valid B D n k N a p x v)
    (hy : Canopy.Changed B D n k N a p v d q w t y time) :
    Receipt B D n k a p d q y (gather D n y) := by
  have hr := data hy.valid.levels hy.frame (Atlas.upper hy.valid.wide)
  exact ⟨frame (Atlas.sound hx) (Atlas.sound hy.valid) hy.valid.levels hy.frame hr,hr.count,
    hr.sparse.length.trans (sparse_count ..)⟩

theorem receive_initial (hy : Canopy.Opened B D n k N (Scene.initial B g) vs q w y time) :
    Receipt B D n k (Scene.initial B g) (Canopy.seed vs) (Scene.initial B g) q y (gather D n y) := by
  have hf := hy.frame
  have ht := data hy.valid.levels hf (Atlas.upper hy.valid.wide)
  refine ⟨⟨ht.valid,?_,fun _ hu hn => packets hf ht hu hn,?_⟩,ht.count,
    ht.sparse.length.trans (sparse_count ..)⟩
  · intro v hv hn i hi
    exact (hf i hi).owner v hv (fun hm => hn (mem_leaves.mpr ⟨i,hi,hm⟩))
  · intro u hu hn
    have hi : high n u<height D := Atlas.in_grid.mp hu
    have hu' := ht.sparse.point hi (Atlas.low_lt n u)
    rw [Atlas.addr_id] at hu'
    obtain ⟨he,hs,_⟩ := (hf _ hi).sparse (low n u) (fun h => hn (hu'.mpr (mem_sparse.mpr (.inl h))))
    refine ⟨he,hs,fun h => ?_⟩
    obtain ⟨v,hv,_⟩ := Save.lit_iff.mp (show Save.lit ∅ ((Canopy.seed vs (high n u)).r)
      (low n u) from h)
    exact False.elim (notMem_empty _ hv)

end
end WM.Notify
