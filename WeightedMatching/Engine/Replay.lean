import WeightedMatching.Engine.Refit
import WeightedMatching.Engine.Connect

/-! The recursive update appends rewiring instructions to a fresh log.
Multiplying its credit by the per-instruction bound pays for processing
these instructions in the outer forests as well. -/
namespace WM.Engine
open Root Machine Machine.Code
open Stage (Impl Fees)
noncomputable section
variable {A σ : Type} {h : ℕ}

def replay (p : Impl A σ) (c : Cfg) (x : σ) (z : Update h) : Memory σ h :=
  let g := balance z.2
  let v := p.replay.fn ((x,[]),z.2,g)
  connect c v z.1

namespace P
def replay (h : ℕ) (p : Impl A σ) : Code ℝ (fun a : Cfg × σ × Update h =>
    Engine.replay p a.1 a.2.1 a.2.2) :=
  let q := arg.snd.snd.snd
  let x := (((arg.snd.fst.pair (atom .nil)).pair
    (q.pair (q.seq Root.P.balance))).seq p.replay.code)
  (arg.fst.pair (x.pair arg.snd.snd.fst)).seq (connect σ h)

theorem replay_time (p : Impl A σ) (c : Cfg) (x : σ) (z : Update h) :
    let i := ((x,([] : Wiring.Log)),z.2,balance z.2)
    (replay h p).time (c,x,z) ≤ p.replay.code.time i +
       (connect σ h).time (c,p.replay.fn i,z.1)+300*Delta.cost z.2+150 := by
  have := Root.P.balance_time z.2
  unfold replay; scalar_time; omega
end P

variable {D : Size} {G : Graph} {f : Fees} {p : Impl A σ} {a : A} {R : Stage.Inv σ}
  {j r v l : ℕ} {S T : State} {u : Cells} {s : Cable.Scene} {x : σ} {g : Save.Gains}
  {z : Update D.h}

theorem Size.payment (D : Size) (f : Fees) (v : ℕ) {e : Delta.Edits} {l : ℕ}
    (hl : Delta.cost e≤2*l) :
    D.credit (v+f.pay e (balance e))+300*Delta.cost e ≤
      D.credit v + D.replay f*l + 100*D.cost := by
  have h₁ := Nat.mul_le_mul_left (D.cost*f.edge) hl
  have h₂ := Nat.mul_le_mul_left (D.cost*f.change) hl
  rw [Size.credit,Size.credit,Size.replay,Fees.pay,balance_length]
  ring_nf at *; omega

theorem Ready.replay (e : Ready D G f p a R) (hv : D.good G S)
    (hg : Priced G D.n S g) (hx : R (Root.image G.r S) g s x v)
    (hc : D.account G j r T u) (hy : D.desk G T u s z.1)
    (hd : Delta.Valid (Root.image G.r S) (Root.image G.r T) z.2) (hl : Delta.cost z.2≤2*l) :
    ∃ v', Live D G R j r (replay p (D.cfg G.r) x z) v' ∧
      (P.replay D.h p).time (D.cfg G.r,x,z) + D.credit v' ≤
        D.credit v + D.replay f*l + 100*D.cost + 290 := by
  have ht := (hc.reach.invariant e.setup).valid
  obtain ⟨_,_,ho⟩ := e.existsSpec
  have hz := ho.replay hx hd (e.layout.allowed ht) (e.layout.legal hv ht hd).legal []
  obtain ⟨s',v',hs,hy',hr⟩ := attach e.ports hy hz
  refine ⟨v',⟨T,u,s',_,hc,hy',hg.updated e.layout hv ht hd,hs⟩,?_⟩
  have := P.replay_time p (D.cfg G.r) x z
  have := D.payment f v hl
  omega
end
end WM.Engine
