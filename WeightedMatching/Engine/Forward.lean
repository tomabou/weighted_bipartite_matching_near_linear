import WeightedMatching.Engine.Replay
namespace WM.Engine
open Root Machine Machine.Code
open Cable (Output Delivers)
open Stage (Impl Fees)
noncomputable section
variable {A σ : Type} {h : ℕ}

def forward (p : Impl A σ) (c : Cfg) (x : Memory σ h) (y : Output) : Memory σ h :=
  let z := Root.choose c.2.2.2.2.1 y
  let d := Desk.send c.1.2 c.2.1.1 x.2 z
  replay p c x.1 (refit c d)

namespace P
def forward (h : ℕ) (p : Impl A σ) : Code ℝ (fun u : Cfg × Memory σ h × Output =>
    Engine.forward p u.1 u.2.1 u.2.2) :=
  let c := arg.fst
  let x := arg.snd.fst
  let z := (c.snd.snd.snd.snd.fst.pair arg.snd.snd).seq Root.P.choose
  let d := (c.fst.snd.pair (c.snd.fst.fst.pair (x.snd.pair z))).seq (Desk.P.send h)
  (c.pair (x.fst.pair ((c.pair d).seq (refit h)))).seq (replay h p)

theorem forward_time (p : Impl A σ) (c : Cfg) (x : Memory σ h) (y : Output) :
    let z := Root.choose c.2.2.2.2.1 y
    let d := Desk.send c.1.2 c.2.1.1 x.2 z
    (forward h p).time (c,x,y) ≤ (Desk.P.send h).time (c.1.2,c.2.1.1,x.2,z)+
      (refit h).time (c,d)+(replay h p).time (c,x.1,Engine.refit c d)+760 := by
  have := Root.P.choose_time c.2.2.2.2.1 y
  unfold forward; scalar_time; omega
end P

variable {D : Size} {G : Graph} {f : Fees} {p : Impl A σ} {a : A} {R : Stage.Inv σ}
  {j r v : ℕ} {S : State} {u : Cells} {s : Cable.Scene} {x : Memory σ D.h} {g : Save.Gains}
  {q : Oracle.Q} {y : Output}

theorem Ready.answer (e : Ready D G f p a R) (hp : ∃ m, Perfect G m)
    (hc : D.account G j r S u) (hg : Priced G D.n S g) {x : σ}
    (hx : R (Root.image G.r S) g s x v) :
    let y := p.ask.fn x
    p.ask.code.time x+Cable.length y ≤ f.ask ∧
    ∃ q, Response G D.K S q y.1 ∧ Delivers D.b D.w 0 D.h s (Root.image G.r S) q y := by
  have hv := (hc.reach.invariant e.setup).valid
  obtain ⟨_,⟨m,hm⟩,hh⟩ := Scale.common_price hp
  have hr := hg.asked e.layout.simple hv.sub (hh m hm).full (hc.reach.keep e.setup (hh m hm))
  obtain ⟨_,hk,ho⟩ := e.existsSpec
  have ha := ho.ask hx hr
  obtain ⟨q,hq,hd⟩ := ha.reply
  exact ⟨ha.spent,q,hg.reply e.layout hv hk hq,hd⟩

theorem Ready.forward (e : Ready D G f p a R)
    (hc : D.account G j r S u) (hy : D.desk G S u s x.2)
    (hg : Priced G D.n S g) (hx : R (Root.image G.r S) g s x.1 v)
    (ha : Response G D.K S q y.1) (hd : Delivers D.b D.w 0 D.h s (Root.image G.r S) q y)
    (hp : 0<q.gamma) (t : ℕ) (ht : t+Cable.length y≤f.ask) :
    ∃ l v', Live D G R (j+1) (r+l) (forward p (D.cfg G.r) x y) v' ∧
      t+(P.forward D.h p).time (D.cfg G.r,x,y)+D.credit v' + 300 ≤
        D.credit v + D.price f*l + D.query f := by
  have hv := (hc.reach.invariant e.setup).valid
  have hz := ha.choose hd e.setup.oneR hp
  have hδ := hz.pulse e.layout.simple hv.sub e.ports D.M
  have hi := hy.send hz.legal
  let z := Root.choose D.K y
  let d := Desk.send D.w D.b x.2 z
  let m := refit (D.cfg G.r) d
  obtain ⟨H,hr,hy',hv',hl,h₁⟩ := refit_spec e.layout e.ports hv hi
  have hc' := hc.next e.setup e.count ha.answer hp hδ hr
  obtain ⟨v',hlive,h₂⟩ := e.replay (z:=m) hv hg hx hc' hy' hv' hl
  refine ⟨H.card,v',hlive,?_⟩
  have h₃ := Desk.P.send_time hy.length hz.legal
  have h₄ := P.forward_time p (D.cfg G.r) x y
  have ht' : t+Forest.bill D.w D.b D.h*z.2.length ≤ D.cost*f.ask := by
    have h := D.credit_le (k:=0)
      (show t+z.2.length+0≤f.ask from (Nat.add_le_add_left (choose_length D.K y) t).trans ht)
    simpa only [Size.credit,mul_zero,add_zero] using h
  simp only [m,d,z,Size.cfg,Size.query,Size.price,add_mul,mul_add,mul_one] at h₁ h₂ h₃ h₄ ht' ⊢
  omega

end
end WM.Engine
