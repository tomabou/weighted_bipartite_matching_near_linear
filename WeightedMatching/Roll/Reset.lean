import WeightedMatching.Roll.Wipe
import WeightedMatching.Roll.Launch
namespace WM.Roll
open Stage Epoch Finset Machine Machine.Code
open Layer (Base SetE Arc)
open Wiring (Log Clean applyLog)
open Save (Gains)
noncomputable section
variable {A σ : Type}

def rebuild (D : ℕ) (P : Impl A σ) (x : Store (State A σ)) :=
  let a := x.1.1.1
  let y := Registry.read a.1.1.1.1 x.1.2.1.2
  launch D P (a,wipe P x,x.1.2.2.1.1.2.1,y)
def due (u : Meta A) := decide (u.1.1.1.2.2 ≤ u.2.2)
def reset (D : ℕ) (P : Impl A σ) (x : Store (State A σ)) :=
  if due x.1.1 then rebuild D P x else x
namespace P
def rebuild (D : ℕ) (Q : Impl A σ) : Code ℝ (Roll.rebuild D Q) :=
  let a := arg.fst.fst.fst
  let y := (a.fst.fst.fst.fst.pair arg.fst.snd.fst.snd).seq Registry.P.read
  let g := arg.fst.snd.snd.fst.fst.snd.fst
  (a.pair ((wipe Q).pair (g.pair y))).seq (launch D Q)
def due : Code ℝ (@Roll.due A) := arg.fst.fst.fst.snd.snd.binary arg.snd.snd .leI
def reset (D : ℕ) (Q : Impl A σ) : Code ℝ (Roll.reset D Q) :=
  branch (arg.fst.fst.seq due) (rebuild D Q) arg
theorem rebuild_time (D : ℕ) (Q : Impl A σ) (x : State A σ) (l : Log) :
    let a := x.1.1
    let z := (a.1.1.1.1,x.2.1.2)
    (rebuild D Q).time (x,l) ≤ (wipe Q).time (x,l)+Registry.P.read.time z+
      (launch D Q).time (a,Roll.wipe Q (x,l),x.2.2.1.1.2.1,Registry.read z.1 z.2)+100 := by
  unfold rebuild; scalar_time; omega
theorem reset_time (D : ℕ) (Q : Impl A σ) (x : State A σ) (l : Log) :
    (reset D Q).time (x,l) ≤ (if Roll.due x.1 then (rebuild D Q).time (x,l) else 0)+60 := by
  unfold reset due; scalar_time; split <;> omega
end P

variable {c : Plan} {E : SetE} {g : Gains} {x : State A σ} {s : Cable.Scene}
  {v : ℕ} {f : Fees} {i : A} {P : Impl A σ} {R : Stage.Inv σ} {loss : ℝ}

theorem valid.read_time (h : valid c f i R E g s x v) :
    Registry.P.read.time (c.n,x.2.1.2)≤c.wipeCost f := by
  obtain ⟨H,hr,ht⟩ := h.registry
  have hh := Registry.P.read_time c.n x.2.1.2 hr.fit
  have hm := Nat.mul_le_mul_left (600*(c.n+1)) ht
  unfold Plan.wipeCost; ring_nf at hh hm ⊢; omega

theorem valid.rebuild (h : valid c f i R E g s x v) (hc : c.Sound)
    (hs : Spec c.child f loss P i R) (hd : due x.1) (l : Log) :
    Done c.parent (valid c f i R E g) s l (Roll.rebuild c.D P (x,l))
      ((Roll.P.rebuild c.D P).time (x,l)) v := by
  have hp := h.param
  have hg := h.gains
  obtain ⟨_,hr,_⟩ := h.registry
  obtain ⟨r,he,hf,ht,hw⟩ := h.wipe hc hs l
  have hx := launch_spec hc hs h.bound hr.read ht g (Roll.wipe P (x,l))
  rw [he] at hx
  simp only [Roll.rebuild,hp,hg,Plan.param,Plan.cal,he]
  apply hx.prepend hf
  have ha := Roll.P.rebuild_time c.D P x l
  have hb := h.read_time
  have hj := c.reset_le hc f
  obtain ⟨_,_,_,w,_,_,_,_,_,hv⟩ := h
  simp only [due,hp,hg,Plan.param,Plan.cal,decide_eq_true_eq,he] at ha hd ⊢
  have := Nat.mul_le_mul_right (c.resetCost f) hd
  omega

def young (c : Plan) (f : Fees) (i : A) (R : Stage.Inv σ) (E : SetE) (g : Gains) :
    Post (State A σ) := fun s x v => valid c f i R E g s x v ∧ x.1.2.2<c.j

theorem valid.reset (h : valid c f i R E g s x v) (hc : c.Sound) (hs : Spec c.child f loss P i R) (l : Log) :
    Done c.parent (young c f i R E g) s l (Roll.reset c.D P (x,l))
      ((Roll.P.reset c.D P).time (x,l)) (v+60) := by
  have ht := Roll.P.reset_time c.D P x l
  simp only [Roll.reset]
  by_cases hd : due x.1
  · rw [if_pos hd] at ht ⊢
    obtain ⟨r,w,h₁,h₂,h₃,h₄⟩ := h.rebuild hc hs hd l
    exact ⟨r,w,h₁,h₂,⟨h₃,hc.budget⟩,by omega⟩
  · rw [if_neg hd] at ht ⊢
    have hp := h.param
    have hh : x.1.2.2<c.j := by
      simp only [due,hp,Plan.param,Plan.cal,decide_eq_true_eq,not_le] at hd; exact hd
    exact ⟨[],v,rfl,Wiring.Safe.empty _ _ _ _,⟨h,hh⟩,by simp only [List.length_nil]; omega⟩
end
end WM.Roll
