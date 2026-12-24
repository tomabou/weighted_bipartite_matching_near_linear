import WeightedMatching.Engine.Boot
import WeightedMatching.Engine.Forward
namespace WM.Engine
open Root Machine Machine.Code
open Stage (Impl Fees)
noncomputable section

variable {A σ : Type} {h : ℕ}
def step (p : Impl A σ) (c : Cfg) (l : ListE) (x : Memory σ h) : Memory σ h ⊕ ListE :=
  let y := p.ask.fn x.1
  if decide (y.1.1≤0) then .inr (Desk.solution c.1.2 c.2.1.2 x.2.2 l)
  else .inl (forward p c x y)
abbrev Body (σ : Type) (h : ℕ) := (Cfg × ListE) × Memory σ h
namespace P
def step (h : ℕ) (p : Impl A σ) : Code ℝ (fun z : Body σ h =>
    Engine.step p z.1.1 z.1.2 z.2) :=
  (arg.snd.fst.seq p.ask.code).extend
    (let c := arg.fst.fst.fst
     let x := arg.fst.snd
     branch (arg.snd.fst.fst.binary (atom .zero) .le)
       ((c.fst.snd.pair (c.snd.fst.snd.pair (x.snd.snd.pair arg.fst.fst.snd))).seq Desk.P.solution).inr
       ((c.pair (x.pair arg.snd)).seq (forward h p)).inl)

theorem exit_time (p : Impl A σ) (c : Cfg) (l : ListE) (x : Memory σ h)
    (hh : (p.ask.fn x.1).1.1≤0) :
    (step h p).time ((c,l),x) ≤ p.ask.code.time x.1+
      Desk.P.solution.time (c.1.2,c.2.1.2,x.2.2,l)+100 := by
  unfold step; scalar_time; simp only [decide_eq_true hh,if_true]; omega

theorem next_time (p : Impl A σ) (c : Cfg) (l : ListE) (x : Memory σ h)
    (hh : ¬(p.ask.fn x.1).1.1≤0) :
    (step h p).time ((c,l),x) ≤ p.ask.code.time x.1+
      (forward h p).time (c,x,p.ask.fn x.1)+80 := by
  unfold step; scalar_time; simp only [decide_eq_false hh,Bool.false_eq_true,if_false]; omega
end P

variable {D : Size} {G : Graph} {f : Fees} {p : Impl A σ} {a : A} {R : Stage.Inv σ}
  {j r v : ℕ} {x : Memory σ D.h}

theorem Ready.step (e : Ready D G f p a R) (hp : ∃ m, Perfect G m)
    (hx : Live D G R j r x v) :
    let c := D.cfg G.r
    let t := (P.step D.h p).time ((c,G.edges),x)
    (∃ l, step p c G.edges x=.inr l ∧ Reduced G l ∧ t≤D.finish + D.query f) ∨
    (∃ y k u, step p c G.edges x=.inl y ∧ Live D G R (j+1) (r+k) y u ∧
      t + D.credit u ≤ D.credit v + D.price f*k+D.query f) := by
  obtain ⟨S,m,s,g,hc,hy,hg,hx⟩ := hx
  obtain ⟨ht,q,ha,hd⟩ := e.answer hp hc hg hx
  dsimp only
  by_cases hh : (p.ask.fn x.1).1.1≤0
  · have hz : q.gamma=0 := le_antisymm (ha.value.symm.trans_le hh) ha.nonneg
    refine .inl ⟨_,by rw [Engine.step,if_pos (decide_eq_true hh)]; rfl,hy.final hp e.setup
      hc.reach ha.answer hz,?_⟩
    have := P.exit_time p (D.cfg G.r) G.edges x hh
    have := (Desk.P.solution_time D.w G.r x.2.2 G.edges).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ e.edges) 15)
    have := Nat.mul_le_mul_right f.ask D.cost_ge
    simp only [Size.cfg,Size.finish,Size.query,one_mul,add_mul] at *
    omega
  · have hz : 0<q.gamma := (lt_of_not_ge hh).trans_eq ha.value
    obtain ⟨k,u,hu,hb⟩ := e.forward hc hy hg hx ha hd hz _ ht
    refine .inr ⟨_,k,u,by simp only [Engine.step,decide_eq_true_eq,if_neg hh],hu,?_⟩
    have := P.next_time p (D.cfg G.r) G.edges x hh
    omega
end
end WM.Engine
