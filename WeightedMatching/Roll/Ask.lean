import WeightedMatching.Roll.State
namespace WM.Roll
open Stage Epoch Finset Machine Machine.Code
open Layer (Base SetE Arc)
open Canopy (height)
open Wiring (Log Clean)
open Save (Gains)
noncomputable section

variable {A σ : Type}
def ask (D : ℕ) (P : Impl A σ) (x : State A σ) :=
  let n := x.1.1.1.1.1.1
  let d := x.1.1.1.2
  let v := x.2.2.1
  Cable.query n (height D) d x.1.2.1 v.1.2.2 v.2 (P.ask.fn x.2.2.2)
namespace P
def ask (D : ℕ) (P : Impl A σ) : Code ℝ (Roll.ask D P) :=
  let u := arg.fst.fst.fst
  let v := arg.snd.snd.fst
  let a := (u.fst.fst.fst.pair (nat (height D))).pair (u.snd.pair v.fst.snd.snd)
  let x := arg.snd.snd.snd.seq (Impl.ask P).code
  (a.pair (arg.fst.snd.fst.pair (v.snd.pair x))).seq Cable.P.query
theorem ask_time (D : ℕ) (P : Impl A σ) (x : State A σ) :
    let n := x.1.1.1.1.1.1; let d := x.1.1.1.2; let v := x.2.2.1
    (ask D P).time x ≤ Cable.P.query.time (((n,height D),d,v.1.2.2),x.1.2.1,v.2,P.ask.fn x.2.2.2)
      +(Impl.ask P).code.time x.2.2.2+12*height D+120 := by
  unfold ask; scalar_time; rw [nat_time]; omega
end P

variable {c : Plan} {E : SetE} {g : Gains} {x : State A σ} {s : Cable.Scene}
  {v : ℕ} {f : Fees} {i : A} {P : Impl A σ} {R : Stage.Inv σ} {loss : ℝ}

theorem valid.ask (h : valid c f i R E g s x v) (hc : c.Sound) (hs : Spec c.child f loss P i R)
    (hg : Oracle.Asked E c.n g) :
    Answer c.parent E g s (c.loss loss) (Roll.ask c.D P x) ((Roll.P.ask c.D P).time x) (c.fees f).ask := by
  obtain ⟨E₀,B,b,t,hp,hj,h₀,hg',h₁,_⟩ := h
  obtain ⟨a,F,m,rfl,rfl,_,_,_,_,_,p,y,g,w,hx⟩ := h₁
  have hv := Atlas.sound hx.valid
  have hm := hx.ready.markedAt p
  have ht := hg'.priced (p:=p) hv.sub (h₀.trans hj) hx.ready.bounds
  let C := c.chart B a p
  have ho : Oracle.Model C F (Delta.price c.n b) x.1.2.1 c.treeLoss c.protectedLoss :=
    ⟨hv,hm,(hx.ready.regular.sub subset_union_right).keys,hv.valid hm ht hx.valid.extendsTo⟩
  obtain ⟨⟨q,hr,hd⟩,hw⟩ := hs.ask hx.child (ho.request hg hx.flow)
  let z := P.ask.fn x.2.2.2
  have hu : 0<z.1.2.2.1 := by
    change 0<(P.ask.fn x.2.2.2).1.2.2.1; rw [hr.value]; exact hr.oracle.cut.pos
  have hn := Oracle.selected hx.queue hu
  have hy := ho.solve hs.nonneg hg hx.flow hx.queue hr c.d
  have hk := Cable.deliver ho hx.wires (Node.snapshot hx.valid) hc.room hc.fits hc.depth hd hn
  constructor
  · simp only [Roll.ask,hp,Plan.param,Plan.cal]
    exact ⟨_,hy,hk⟩
  · have hh := Roll.P.ask_time c.D P x
    have hq := Cable.P.query_time c.d x.2.2.1.1.2.2 x.1.2.1 z hx.queue hu
    have hl := Cable.query_length c.n c.h c.d x.1.2.1 x.2.2.1.1.2.2 x.2.2.1.2 z
    simp only [Roll.ask,hp,Plan.param,Plan.cal,Plan.fees,Plan.h,Plan.chart,Atlas.chart,z] at hh hq hl ⊢
    omega

end
end WM.Roll
