import WeightedMatching.Epoch.Form
namespace WM.Epoch
open Stage Finset Machine Machine.Code
open Layer (Base SetE)
open Track (Scene)
open Wiring (Log applyLog)
open Save (Gains)
open Canopy (height Device Ladder)
noncomputable section

variable {c : Plan} {E : SetE} {B : Base} {g : Gains} {z : Parts}
  {y : Device} {p : Ladder} {v t : ℕ} {f : Fees}

theorem P.setup_time (h : Split c E B z)
    (hy : Canopy.Opened B c.D c.n c.k c.N (Scene.initial B g) z.1 p v (c.tree g z) t) :
    (setup c.D).time (c.unit g z) ≤ (Canopy.P.start c.D).time (Epoch.canopy (c.unit g z))+
      100000*(c.n+c.h+1)^2*(c.N+Canopy.size B c.h (c.tree g z).2.2+1) := by
  have hr := Notify.receive_initial hy
  have hu := Notify.P.gather_time B c.D c.n (c.tree g z)
  have hh : z.1.length+z.2.2.length+(Notify.gather c.D c.n (c.tree g z)).2.1.length+1 ≤
      c.N+3*Canopy.size B c.h (c.tree g z).2.2+1 := by
    have := h.size; have hf := hr.dense; unfold Notify.cost at hf; unfold Plan.h; omega
  have hd := (draft_time c.D c.n c.d g z (c.tree g z) hr.frame.valid.rows).trans
    (Nat.mul_le_mul_left _ hh)
  unfold setup assemble canopy; scalar_time
  simp only [Plan.tree,Plan.unit,Plan.cal,Plan.h] at hu hd ⊢
  ring_nf at hu hd ⊢; omega

theorem out_length (c : Plan) (g : Gains) (z : Parts) :
    (c.out g z).2.1.length=z.2.2.length := Wiring.first_length .. 

def Plan.bootCost (c : Plan) (f : Fees) :=
  c.factor f*(Canopy.launchCost c.D c.n c.k c.N+2*c.N+5)+f.startup

theorem initial_cost (h : Split c E B z) (f : Fees)
    (hy : Canopy.Opened B c.D c.n c.k c.N (Scene.initial B g) z.1 p v (c.tree g z)
      ((Canopy.P.start c.D).time (canopy (c.unit g z)))) :
    (P.setup c.D).time (c.unit g z)+39*(c.out g z).2.1.length+300+
      c.charge f B (Scene.initial B g) p v+f.startup ≤ c.bootCost f := by
  have ht := P.setup_time h hy
  have hx := h.size
  have hh := Nat.mul_le_mul_left (c.factor f) hy.localCost
  have h₀ := Nat.eq_zero_of_le_zero ((Nat.le_add_left _ _).trans_eq hy.childCost)
  have hf := c.factor_ge f
  have hp : 1≤c.factor f := by have := c.rate_large; omega
  have hu := Nat.mul_le_mul_right ((Canopy.P.start c.D).time (canopy (c.unit g z))) hp
  have hs := Nat.mul_le_mul_right (c.N+Canopy.size B c.h (c.tree g z).2.2+1) hf
  have hn := Nat.mul_le_mul_right c.N hf
  have hr := c.rate_large
  rw [out_length,Plan.charge,h₀,mul_zero,add_zero]
  unfold Plan.localRate Plan.h at hr hf hn hs
  unfold Plan.h at ht
  unfold Plan.bootCost
  ring_nf at hh ht hs hn hf hr hu ⊢; omega
end
end WM.Epoch
