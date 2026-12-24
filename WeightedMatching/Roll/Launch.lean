import WeightedMatching.Roll.State
namespace WM.Roll
open Stage Epoch Finset Machine Machine.Code
open Layer (Base SetE Arc)
open Wiring (Log Clean)
open Save (Gains)
open Oracle (Lists Arcs)
noncomputable section
variable {A σ : Type}

def finish (D : ℕ) (P : Impl A σ) (a : Boot A) :=
  let z := a.2.2.2
  let y := (adding D P).many.fn (0,boot D P a,z.2.1.2.1)
  combine (a.1,z.2.1.2.2,0) y
def launch (D : ℕ) (P : Impl A σ) (a : Init (Epoch.Params A)) :=
  let z := divide D (a.1.1.1,a.2.2.2)
  finish D P (a.1,a.2.1,a.2.2.1,z)

namespace P
def finish (D : ℕ) (P : Impl A σ) : Code ℝ (Roll.finish D P) :=
  let z := arg.snd.snd.snd
  let p := arg.fst.pair (z.snd.fst.snd.snd.pair (atom .zeroI))
  let u := (atom .zeroI).pair ((Epoch.P.boot D P).pair z.snd.fst.snd.fst)
  (p.pair (u.seq (adding D P).many.code)).seq combine
def launch (D : ℕ) (P : Impl A σ) : Code ℝ (Roll.launch D P) :=
  let z := (arg.fst.fst.fst.pair arg.snd.snd.snd).seq (Epoch.P.divide D)
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair z))).seq (finish D P)

theorem finish_time (D : ℕ) (P : Impl A σ) (a : Boot A) :
    (finish D P).time a ≤ (Epoch.P.boot D P).time a+
      (adding D P).many.code.time (0,boot D P a,a.2.2.2.2.1.2.1)+120 := by
  unfold finish combine; scalar_time; omega
theorem launch_time (D : ℕ) (P : Impl A σ) (a : Epoch.Params A) (l : Log) (g : Gains) (z : Arcs) :
    (launch D P).time (a,l,g,z) ≤ (Epoch.P.divide D).time (a.1.1,z)+
      (finish D P).time (a,l,g,divide D (a.1.1,z))+60 := by
  unfold launch; scalar_time; omega
end P

variable {c : Plan} {E : SetE} {B : Base} {z : Parts} {y : Arcs} {s : Cable.Scene}
  {f : Fees} {i : A} {P : Impl A σ} {R : Stage.Inv σ} {loss : ℝ}

def after (c : Plan) (f : Fees) := c.bootCost f+(c.editCost f+20)*c.initialSize+132

theorem finish_spec (hc : c.Sound) (hs : Spec c.child f loss P i R)
    (hz : Split c E B z) (hb : c.allowed E) (hl : Clean s c.d c.last) (g : Gains) (l : Log) :
    Done c.parent (valid c f i R E g) s l (finish c.D P (c.param i,l,g,z))
      ((Roll.P.finish c.D P).time (c.param i,l,g,z)) (after c f) := by
  have hx := boot_spec hz hc hs hl l g
  have he : c.allowed (B.E ∪ z.2.1.2.1.toFinset) := hz.union.symm ▸ hb
  have hv := hx.thenDo (c:=(c.editCost f+20)*z.2.1.2.1.length+12) (fun s v h => by
    rw [← Nat.add_assoc]
    exact h.many hc hs (by have := hz.small; unfold Plan.cap; omega) hz.fresh hz.apart he _)
  rw [hz.union] at hv
  obtain ⟨u,v,h₁,h₂,h₃,h₄⟩ := hv
  refine ⟨u,v,h₁,h₂,⟨E,B,z.2.1.1,v,rfl,Nat.zero_le _,by rw [sdiff_self]; exact Nat.zero_le _,
    hz.guard,h₃.mono ?_,?_⟩,?_⟩
  · change 0+z.2.1.2.1.length≤c.initialSize+0
    have := hz.small; omega
  · change v=v+0*c.resetCost f; simp
  · have ht := Roll.P.finish_time c.D P (c.param i,l,g,z)
    have hh := Nat.mul_le_mul_left (c.editCost f+20) hz.small
    simp only [Prod.mk.eta,after] at ht h₄ ⊢; omega

theorem launch_spec (hc : c.Sound) (hs : Spec c.child f loss P i R)
    (hb : c.allowed E) (hy : Lists E y) (hl : Clean s c.d c.last) (g : Gains) (l : Log) :
    Done c.parent (valid c f i R E g) s l (launch c.D P (c.param i,l,g,y))
      ((Roll.P.launch c.D P).time (c.param i,l,g,y)) (c.launch f) := by
  obtain ⟨⟨B,hz⟩,ht⟩ := split_spec hc hb hy
  apply (finish_spec hc hs hz hb hl g l).weaken
  have hh := Roll.P.launch_time c.D P (c.param i) l g y
  have hu := Nat.mul_le_mul_right c.N (c.factor_ge f)
  simp only [Plan.param,Plan.launch,Plan.prepare,after,Plan.bootCost] at hh ⊢
  ring_nf at hu ⊢; omega
end
end WM.Roll
