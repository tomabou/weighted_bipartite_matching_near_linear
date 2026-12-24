import WeightedMatching.Engine.Model
namespace WM.Engine
open Root Machine Machine.Code
open Stage (Store Post Done)
noncomputable section
variable {σ : Type} {h : ℕ}
def connect (c : Cfg) (x : Store σ) (y : Desk.Mem h) : Memory σ h :=
  (x.1,Desk.change c.1.2 c.2.1.1 y x.2)
namespace P
def connect (σ : Type) (h : ℕ) : Code ℝ (fun z : Cfg × Store σ × Desk.Mem h =>
    Engine.connect z.1 z.2.1 z.2.2) :=
  arg.snd.fst.fst.pair ((arg.fst.fst.snd.pair (arg.fst.snd.fst.fst.pair
    (arg.snd.snd.pair arg.snd.fst.snd))).seq (Desk.P.change h))
theorem connect_time (c : Cfg) (x : Store σ) (y : Desk.Mem h) :
    (connect σ h).time (c,x,y) ≤ (Desk.P.change h).time (c.1.2,c.2.1.1,y,x.2)+60 := by
  unfold connect; scalar_time; omega
end P

variable {D : Size} {G : Graph} {S : State} {u : Cells} {s : Cable.Scene}
  {x : Store σ} {y : Desk.Mem D.h} {H : Post σ} {a q : ℕ}

theorem attach (hb : 0<D.b) (hd : D.desk G S u s y) (hx : Done D.limits H s [] x a q) :
    let z := connect (D.cfg G.r) x y
    ∃ s' v, H s' z.1 v ∧ D.desk G S u s' z.2 ∧
      a + (P.connect σ D.h).time (D.cfg G.r,x,y) + D.credit v ≤ D.credit q+140 := by
  obtain ⟨l,v,hl,hs,hh,ht⟩ := hx
  rw [List.append_nil] at hl
  have hm : Wiring.Safe D.w D.b 0 D.h x.2 := hl.symm ▸ hs
  rw [← hl] at hh ht
  refine ⟨_,v,hh,hd.change hm,?_⟩
  have hc := P.connect_time (D.cfg G.r) x y
  have := Desk.P.change_time hd.length hb hm
  have := D.credit_le ht
  simp only [Size.cfg] at *
  omega
end
end WM.Engine
