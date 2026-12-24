import WeightedMatching.Engine.Step

/-! A complete run of the outer loop. Credit is spent on dynamic
updates. The second accounting variable r is the cumulative number
of reports. Neither one is computed by the program. -/
namespace WM.Engine
open Root Machine Machine.Code
open Stage (Impl Fees)
noncomputable section

variable {A σ : Type} {h : ℕ}
def fuel (c : Cfg) := Scale.stopBound c.2.2.1.1 c.2.2.1.2 c.2.2.2.1.1
def run (h : ℕ) (p : Impl A σ) (i : Input A) :=
  iterate (Engine.step p i.1 i.2.2.2) (fuel i.1) (boot h p i)
def execute (h : ℕ) (p : Impl A σ) (i : Input A) :=
  (run h p i).elim (fun _ => i.2.2.2) id

namespace P
def fuel : Code ℝ Engine.fuel :=
  let l := arg.snd.snd.fst.fst
  let m := arg.snd.snd.fst.snd
  let k := arg.snd.snd.snd.fst.fst
  (atom .oneI).binary (((((nat 2).seq (powI 15)).binary (k.seq (powI 4)) .mulI).binary m
    .mulI).binary ((atom .oneI).binary ((nat 7).binary l .mulI) .plusI) .mulI) .plusI
def body (h : ℕ) (p : Impl A σ) : Code ℝ (fun u : Input A × Memory σ h =>
    Engine.step p u.1.1 u.1.2.2.2 u.2) :=
  ((arg.fst.fst.pair arg.fst.snd.snd.snd).pair arg.snd).seq (step h p)
def run (h : ℕ) (p : Impl A σ) : Code ℝ (Engine.run h p) :=
  loop (arg.fst.seq fuel) (boot h p) (body h p)
def execute (h : ℕ) (p : Impl A σ) : Code ℝ (Engine.execute h p) :=
  caseSum (run h p) arg.fst.snd.snd.snd arg.snd

theorem fuel_time (c : Cfg) : fuel.time c ≤ 190 := by
  unfold fuel; scalar_time; simp only [nat_time,powI_time]; omega
theorem body_time (p : Impl A σ) (i : Input A) (x : Memory σ h) :
    ((body h p).run (i,x)).time + 6 ≤ (step h p).time ((i.1,i.2.2.2),x)+40 := by
  change (body h p).time (i,x)+6≤_
  unfold body; scalar_time; omega

theorem run_time (p : Impl A σ) (i : Input A) (h : ℕ) :
    (run h p).time i ≤ (boot h p).time i +
      (runLoop (fun x => (body h p).run (i,x)) (Engine.fuel i.1) (Engine.boot h p i)).time+200 := by
  have := fuel_time i.1
  unfold run
  simp only [time,Code.run,Code.value,Op.eval_eq,Op.steps]
  unfold time at this; omega

theorem execute_time (p : Impl A σ) (i : Input A) (h : ℕ) :
    (execute h p).time i ≤ (run h p).time i+15 := by
  unfold execute; scalar_time; cases Engine.run h p i <;> simp only [Sum.elim] <;> omega
end P

variable {D : Size} {G : Graph} {f : Fees} {p : Impl A σ} {a : A} {R : Stage.Inv σ}
  {j r v : ℕ} {x : Memory σ D.h} {m : ListE}

theorem Ready.loop (e : Ready D G f p a R) (hp : Perfect G m)
    (hx : Live D G R j r x v) (k : ℕ) (hk : j+k=D.budget) :
    let i := (D.cfg G.r,a,m,G.edges)
    ∃ l, iterate (Engine.step p (D.cfg G.r) G.edges) k x=.inr l ∧ Reduced G l ∧
      (runLoop (fun z => (P.body D.h p).run (i,z)) k x).time + D.price f*r ≤
        D.credit v + (D.query f+40)*k + D.finish + D.price f*(D.F.card*D.budget) := by
  induction k generalizing j r v x with
  | zero =>
    have := (e.order ⟨m,hp⟩ hx).1; omega
  | succ k ih =>
    have ht := P.body_time p (D.cfg G.r,a,m,G.edges) x
    dsimp only at ht ⊢
    rcases e.step ⟨m,hp⟩ hx with ⟨l,he,hl,hc⟩|⟨y,d,u,he,hy,hc⟩
    · have hh := e.order ⟨m,hp⟩ hx
      have hm := Nat.mul_le_mul_left (D.price f) (hh.2.trans (Nat.mul_le_mul_left _ hh.1.le))
      refine ⟨l,by rw [iterate,he],hl,?_⟩
      simp only [runLoop,Code.value,he,Nat.mul_succ]
      omega
    · obtain ⟨l,ha,hl,hb⟩ := ih hy (by omega)
      refine ⟨l,by rw [iterate,he]; exact ha,hl,?_⟩
      simp only [runLoop,Code.value,he,Nat.mul_succ]
      rw [Nat.mul_add] at hb
      omega

theorem Ready.complete (e : Ready D G f p a R) (hp : Perfect G m) :
    let i := (D.cfg G.r,a,m,G.edges)
    Reduced G (execute D.h p i) ∧ (P.execute D.h p).time i≤D.total f := by
  let i := (D.cfg G.r,a,m,G.edges)
  obtain ⟨v,hx,hb⟩ := e.boot hp
  obtain ⟨l,he,hl,ht⟩ := e.loop hp hx D.budget (Nat.zero_add _)
  have h : run D.h p i=.inr l := he
  refine ⟨by change Reduced G (execute D.h p i); rw [execute,h]; exact hl,?_⟩
  have hu := P.run_time p i D.h
  have hv := P.execute_time p i D.h
  have hq : fuel i.1=D.budget := rfl
  rw [hq] at hu
  unfold Size.total
  dsimp only [i] at hu hv ⊢
  omega

end
end WM.Engine
