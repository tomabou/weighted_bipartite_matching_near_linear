import WeightedMatching.Epoch.Memo
namespace WM.Epoch
open Stage Machine Machine.Code
open Layer (Base SetE Arc)
open Canopy (height Ladder Device)
open Track (Scene)
open Flow (Changes)
open Wiring (Log)
noncomputable section

variable {B : Base} {c : Plan} {f : Fees} {b : Delta.Prices} {x : Local} {y : Device} {r : Changes}
    {l : Notify.Log} {v : ℕ} {a d : Scene} {p q : Ladder}

def request (c : Plan) (b : Delta.Prices) (x : Local) (y : Device) (r : Changes) : Task :=
  ((c.args b,x),y,r)
def msg (c : Plan) (b : Delta.Prices) (x : Local) (y : Device) (r : Changes) :=
  memo c.D (request c b x y r)

namespace P

theorem increments_time (b : Delta.Prices) (x : Local) (y : Device) (hr : r.length≤1)
    (hl : Save.onList (Atlas.grid c.h c.n) l.2.1) :
    (increments c.D).time (request c b x y r,l) ≤ 5000*(c.n+c.h+1)*(l.2.1.length+1) := by
  have := Flow.P.changes_time x.1.2.2 y.2.2 hl
  unfold increments; apply le_trans (append_le _ _ _)
  scalar_time; simp only [request,Plan.args,nat_time,Plan.h] at *
  ring_nf at *; omega
theorem pack_time (b : Delta.Prices) (x : Local) (hr : r.length≤1)
    (hl : Notify.Valid B c.n c.h l) (hy : Canopy.Valid B c.D c.n c.k c.N d q y v) :
    (pack c.D).time (request c b x y r,l) ≤
      24000*(c.n+c.h+1)^2*(Notify.cost B l+1) := by
  have ht := Priority.P.refresh_time y.2.2 x.2 hl.rows
  have hr' := increments_time b x y hr hl.rows
  have hd := Delta.P.send_time x.1.2.2 y.2.2 b Delta.empty hl.changes
  have hu : l.1.toFinset ⊆ B.X := fun _ hm => hl.sub _ (List.mem_toFinset.mp hm)
  have hw := Wiring.P.refresh_time (t:=y.1.1.2.1) hy.context.toInfo.index hu c.d c.h y.2.2 b
  unfold pack; scalar_time
  simp only [request,Plan.args,nat_time,Plan.h,Notify.cost,Delta.empty,Delta.cost,List.length_nil] at *
  ring_nf at *; omega

theorem memo_time (b : Delta.Prices) (x : Local) (hr : r.length≤1)
    (hl : Notify.Receipt B c.D c.n c.k a p d q y (Notify.gather c.D c.n y))
    (hy : Canopy.Valid B c.D c.n c.k c.N d q y v) :
    (memo c.D).time (request c b x y r) ≤
      100000*(c.n+c.h+1)^2*(Canopy.size B c.h y.2.2+1) := by
  have ht := Notify.P.gather_time B c.D c.n y
  have hh := (pack_time (c:=c) b x hr hl.frame.valid hy).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hl.dense _))
  unfold memo; scalar_time
  simp only [request,Plan.args,Plan.h] at *
  ring_nf at *; omega

end P

theorem msg_length (b : Delta.Prices) (x : Local) (r : Changes)
    (hl : Notify.Receipt B c.D c.n c.k a p d q y (Notify.gather c.D c.n y))
    (hy : Canopy.Valid B c.D c.n c.k c.N d q y v) :
    (msg c b x y r).2.1.length ≤ 3*Canopy.size B c.h y.2.2 := by
  have hu : (Notify.gather c.D c.n y).1.toFinset ⊆ B.X :=
    fun _ hm => hl.frame.valid.sub _ (List.mem_toFinset.mp hm)
  apply (Wiring.refresh_length (t:=y.1.1.2.1) hy.context.toInfo.index hu c.d c.h y.2.2 b).trans
  apply le_trans _ hl.dense
  unfold Notify.cost; omega

theorem pay_bound (f : Fees) (b : Delta.Prices) (x : Local) (hr : r.length≤1)
    (hl : Notify.Receipt B c.D c.n c.k a p d q y (Notify.gather c.D c.n y)) :
    let m := msg c b x y r
    f.pay m.2.2.1 m.2.2.2 ≤ Plan.smallRate f*Canopy.small c.h y.2.2+
      13*f.change*(Canopy.size B c.h y.2.2+1)+100 := by
  have hd := Nat.mul_le_mul_left f.edge ((Delta.count c.n c.h x.1.2.2 y.2.2
      (Notify.gather c.D c.n y).2.2 b Delta.empty).trans
    (show 2*(Notify.gather c.D c.n y).2.2.length+Delta.cost Delta.empty ≤
      2*Canopy.small c.h y.2.2 by
        have := hl.sparse; change 2*_+0≤2*Canopy.small (height c.D) y.2.2; omega))
  have hs : (msg c b x y r).2.2.2.length ≤ 13*(Canopy.size B c.h y.2.2+1) := by
    simp only [msg,memo,pack,request,Plan.args,List.length_append,Flow.changes_length]
    have := hl.dense; unfold Notify.cost at this; unfold Plan.h; omega
  have ht := Nat.mul_le_mul_left f.change hs
  change f.edge*Delta.cost (Delta.send c.n c.h x.1.2.2 y.2.2 (Notify.gather c.D c.n y).2.2 b Delta.empty)
    + f.change*(msg c b x y r).2.2.2.length+100≤_
  unfold Plan.smallRate; ring_nf at hd ht ⊢; omega

theorem package_cost (f : Fees) (b : Delta.Prices) (x : Local) (hr : r.length≤1)
    (hl : Notify.Receipt B c.D c.n c.k a p d q y (Notify.gather c.D c.n y))
    (hy : Canopy.Valid B c.D c.n c.k c.N d q y v) :
    let m := msg c b x y r
    (P.memo c.D).time (request c b x y r)+39*m.2.1.length+180+f.pay m.2.2.1 m.2.2.2 ≤
      c.factor f*(Canopy.size B c.h y.2.2+1)+Plan.smallRate f*Canopy.small c.h y.2.2 := by
  have h₁ := P.memo_time (c:=c) b x hr hl hy
  have h₂ := msg_length (c:=c) b x r hl hy
  have h₃ := pay_bound (c:=c) f b x hr hl
  dsimp only at h₃ ⊢
  unfold Plan.factor Plan.localRate
  ring_nf at h₁ h₃ ⊢; omega
end
end WM.Epoch
