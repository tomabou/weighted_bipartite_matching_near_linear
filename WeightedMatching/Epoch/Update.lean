import WeightedMatching.Epoch.Time
namespace WM.Epoch
open Stage Finset
open Layer (Base SetE)
open Canopy (height Ladder Device)
open Track (Scene)
open Flow (Changes)
open Save (Gains)
open Wiring (Log Above applyLog)
noncomputable section

variable {A σ : Type} {c : Plan} {B : Base} {a d : Scene} {p q : Ladder} {F : SetE}
  {b : Delta.Prices} {r : Changes} {u v w t j time : ℕ} {x : Core σ} {y : Device}
  {g : Gains} {s z : Cable.Scene} {f : Fees} {R : Stage.Inv σ}
  {P : Impl A σ} {i : A} {loss : ℝ}
def Plan.stepCost (c : Plan) (f : Fees) (u : ℕ) :=
  c.localCost f+Plan.smallRate f*Canopy.capacity c.D c.n c.k*u

theorem charge_budget (f : Fees) (hy : Canopy.Changed B c.D c.n c.k c.N a p v d q j u y time) :
    time+c.factor f*(Canopy.size B c.h y.2.2+1)+Plan.smallRate f*Canopy.small c.h y.2.2+
      c.charge f B d q j ≤ c.charge f B a p v+c.stepCost f u := by
  have ht := Nat.mul_le_mul_left (c.factor f) hy.localCost
  have hc := Nat.mul_le_mul_left (Plan.smallRate f) hy.childCost
  have hf : 1 ≤ c.factor f := by have := c.factor_ge f; have := c.rate_large; omega
  have hu := Nat.mul_le_mul_right time hf
  unfold Plan.stepCost Plan.localCost Plan.charge Plan.h
  ring_nf at ht hc hu ⊢; omega

theorem Live.work (h : Live c f R B b a F s x t p v g w) (hc : c.Sound) (hs : Spec c.child f loss P i R)
    (hy : Canopy.Changed B c.D c.n c.k c.N a p v d q j u y time)
    (hr : r.length≤1) (hb : Flow.Baseline (c.chart B a p) (c.chart B d q) r)
    (hn : d.H ⊆ a.H) (he : Ready c B d F)
    (ho : Cable.Shows (d.H ∪ F) (Cable.edge (c.chart B a p) (Delta.price c.n b)) (z c.d))
    (hz : Above s z (c.d+1)) (l : Log) :
    Done c.parent (Active c f R B b d F) z l (Epoch.work c.D P ((c.args b,x,l),y,r))
      (time+(Epoch.P.work c.D P).time ((c.args b,x,l),y,r)) (t+c.stepCost f u) := by
  let m := msg c b x.1 y r
  let C := c.chart B a p
  let K := c.chart B d q
  let price := Delta.price c.n b
  have hl := Notify.receive h.valid hy
  have hv := Node.revised h.valid hy
  have hm : Flow.Moved C K m.2.2.2 := Flow.moved hv hb
  have hd : Delta.Valid (C.children F price) (K.children F price) m.2.2.1 :=
    Delta.correct hv (Delta.unchanged F) b
  have h₀ := Atlas.sound hy.valid
  have hi : Layer.Current B c.n d.H y.1.1.2.1 := hy.valid.context.toInfo.index
  have hu := Wiring.contained hv.frame rfl
  have hw : Wiring.Fine c.bits (Cable.width c.h) c.d m.2.1 :=
    Wiring.refresh_fine h₀ hc.room hc.fits he.ordinary hy.valid.levels hi hu b c.d
  have h₁ : Cable.Wired K F price (applyLog m.2.1 z c.d) :=
    Wiring.refreshed h₀ he.regular hy.valid.levels hi hv.frame rfl rfl rfl hn h.ready.disjoint ho
  have h₂ : R (C.children F price) g (applyLog m.2.1 z) x.2 w :=
    hs.above h.child fun k hk => (hz k hk).trans (hw.above z k hk)
  obtain ⟨l',w',ha,hb',hx,ht⟩ := hs.replay h₂ hd (he.allowed hy.valid b) hm.1 (m.2.1++l)
  refine ⟨l'++m.2.1,c.charge f B d q j+w',?_,Wiring.Safe.append (Plan.lower hb') (hc.safe hw),?_,?_⟩
  · rw [List.append_assoc]; exact ha
  · rw [Wiring.append]
    refine ⟨q,j,Flow.applyAll (Atlas.next c.n) g m.2.2.2,w',⟨he,hy.valid,
      Priority.update hv h.queue,?_,hm.carries rfl h.flow,hx,rfl⟩⟩
    rw [Plan.previous hb']; exact h₁
  · have hm' := package_cost (c:=c) f b x.1 hr hl hy.valid
    have hj := charge_budget (c:=c) f hy
    have hwork : (Epoch.P.work c.D P).time ((c.args b,x,l),y,r) ≤
        (Epoch.P.memo c.D).time (request c b x.1 y r)+
        P.replay.code.time ((x.2,m.2.1++l),m.2.2.1,m.2.2.2)+38*m.2.1.length+180 :=
      Epoch.P.work_time c.D P (c.args b) x l y r
    rw [List.length_append,h.paid]
    simp only [m,Prod.mk.eta] at hwork hm' ht ⊢
    omega
end
end WM.Epoch
