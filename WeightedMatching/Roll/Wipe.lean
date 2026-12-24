import WeightedMatching.Roll.State
namespace WM.Roll
open Stage Epoch Finset Machine Machine.Code
open Layer (Base SetE Arc)
open Wiring (Log Clean applyLog)
open Save (Gains)
noncomputable section
variable {A σ : Type}

def wipe (P : Impl A σ) (x : Store (State A σ)) :=
  let u := Wiring.flush x.1.1.1.1.2 x.1.2.1.2.1
  P.wipe.fn (x.1.2.2.2,u++x.2)
namespace P
def wipe (Q : Impl A σ) : Code ℝ (Roll.wipe Q) :=
  let d := arg.fst.fst.fst.fst.snd
  let u := (d.pair arg.fst.snd.fst.snd.fst).seq Wiring.P.flush
  (arg.fst.snd.snd.snd.pair (u.append arg.snd)).seq Q.wipe.code
theorem wipe_time (Q : Impl A σ) (x : State A σ) (l : Log) :
    let u := Wiring.flush x.1.1.1.2 x.2.1.2.1
    (wipe Q).time (x,l) ≤ Q.wipe.code.time (x.2.2.2,u++l)+160*x.2.1.2.1.length+120 := by
  let d := (arg (W:=ℝ) (Γ:=Store (State A σ))).fst.fst.fst.fst.snd
  let u := (d.pair arg.fst.snd.fst.snd.fst).seq Wiring.P.flush
  have hh := u.append_le arg.snd (x,l)
  have ht := Wiring.P.flush_time x.1.1.1.2 x.2.1.2.1
  simp only [wipe,u,d,arg,fst,snd,time_pair,time_seq,time_atom,WM.Machine.Op.steps] at hh ⊢
  have hl (j : ℕ) (r : List ℕ) : (Wiring.flush j r).length=r.length := List.length_map _
  rw [hl] at hh; omega
end P

variable {c : Plan} {E : SetE} {g : Gains} {x : State A σ} {s : Cable.Scene}
  {v : ℕ} {f : Fees} {i : A} {P : Impl A σ} {R : Stage.Inv σ} {loss : ℝ}

theorem valid.wipe (h : valid c f i R E g s x v) (hc : c.Sound) (hs : Spec c.child f loss P i R)
    (l : Log) : Wiped c.parent s l (Roll.wipe P (x,l)) ((Roll.P.wipe P).time (x,l)) (c.wipeCost f) := by
  obtain ⟨E₀,B,b,t,hp,hj,h₀,hg',h₁,_⟩ := h
  obtain ⟨a,F,m,rfl,rfl,_,_,hr,hk,_,p,y,g,w,hx⟩ := h₁
  let u := Wiring.flush c.d x.2.1.2.1
  have hu := Wiring.flush_fine hc.room hr c.d (Cable.width c.h)
  have hb := Wiring.flushed hr hx.wires
  have hh := hs.above hx.child (hu.above s)
  obtain ⟨r,he,hf,ht,hw⟩ := hs.wipe hh (u++l)
  refine ⟨r++u,?_,Wiring.Safe.append (Plan.lower hf) (hc.safe hu),?_,?_⟩
  · simp only [Roll.wipe,hp,Plan.param,List.append_assoc]; exact he
  · intro j hj hlt
    rw [Wiring.append]
    change c.d ≤ j at hj
    rcases hj.eq_or_lt with he|hi
    · subst j; rw [Plan.previous hf]; exact hb
    exact ht j hi hlt
  · have hi := Roll.P.wipe_time P x l
    have hh : x.2.1.2.1.length ≤ c.N+c.cap := by unfold Plan.cap; omega
    have h₁ : u.length=x.2.1.2.1.length := List.length_map _
    rw [List.length_append,h₁]
    simp only [hp,Plan.param,u,Plan.wipeCost] at hi hw ⊢
    ring_nf; omega

end
end WM.Roll
