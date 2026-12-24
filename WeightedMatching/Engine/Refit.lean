import WeightedMatching.Engine.Model
namespace WM.Engine
open Root Machine Machine.Code
open Batch (after reset Reports)
noncomputable section
variable {h : ℕ}

abbrev Update (h : ℕ) := Desk.Mem h × Delta.Edits
def refit (c : Cfg) (x : Desk.Mem h) : Update h :=
  let l := Desk.report c.1.2 c.2.2.1.2 x
  let y := Desk.refresh c.1.2 c.2.1.2 c.2.2.1.1 c.2.2.2.1.2 c.2.2.2.2.2 x l
  (y,Desk.edits c.1.2 c.2.1.2 x.2 y.2 l)

namespace P
def refit (h : ℕ) : Code ℝ (fun a : Cfg × Desk.Mem h => Engine.refit a.1 a.2) :=
  ((arg.fst.fst.snd.pair (arg.fst.snd.snd.fst.snd.pair arg.snd)).seq (Desk.P.report h)).extend
    ((let c := arg.fst.fst
      (c.snd.snd.snd.snd.snd.pair (c.fst.snd.pair (c.snd.fst.snd.pair (c.snd.snd.fst.fst.pair
        (c.snd.snd.snd.fst.snd.pair (arg.fst.snd.pair arg.snd)))))).seq (Desk.P.refresh h)).extend
      (let c := arg.fst.fst.fst
       arg.snd.pair ((c.fst.snd.pair (c.snd.fst.snd.pair
         (arg.fst.fst.snd.snd.pair (arg.snd.snd.pair arg.fst.snd)))).seq Desk.P.edits)))

theorem refit_time (c : Cfg) (x : Desk.Mem h) :
    let l := Desk.report c.1.2 c.2.2.1.2 x
    let y := Desk.refresh c.1.2 c.2.1.2 c.2.2.1.1 c.2.2.2.1.2 c.2.2.2.2.2 x l
    (refit h).time (c,x) ≤ (Desk.P.report h).time (c.1.2,c.2.2.1.2,x) +
      (Desk.P.refresh h).time (c.2.2.2.2.2,c.1.2,c.2.1.2,c.2.2.1.1,c.2.2.2.1.2,x,l) +
      Desk.P.edits.time (c.1.2,c.2.1.2,x.2,y.2,l)+240 := by
  unfold refit; scalar_time; omega
end P

variable {D : Size} {G : Graph} {S : State} {u : Cells} {s : Cable.Scene}
  {x : Desk.Mem D.h}
theorem refit_spec (a : D.layout G) (hb : 0<D.b) (hv : D.good G S)
    (hx : D.desk G S u s x) :
    let z := refit (D.cfg G.r) x
    ∃ H, Reports D.K D.F S u H ∧
      D.desk G (after D.L D.M D.F S u H) (reset D.F u H) s z.1 ∧
      Delta.Valid (Root.image G.r S) (Root.image G.r (after D.L D.M D.F S u H)) z.2 ∧
      Delta.cost z.2 ≤ 2*H.card ∧
      (P.refit D.h).time (D.cfg G.r,x) ≤ D.report*(H.card+1) := by
  have hm := (Finset.card_le_card hv.sub).trans a.setup.card
  obtain ⟨H,hr,hl,ht⟩ := hx.report hb (hv.pos a.setup.pos) hm
  have hs : H ⊆ S.live := fun e he => ((hr e).mp he).1
  have hy := hx.refresh hl hs D.L D.M
  refine ⟨H,hr,hy,hx.edits hl hs hy,?_,?_⟩
  · rw [← hl.length]; exact Desk.edits_le .. 
  · let l := Desk.report D.w D.M x
    let y := Desk.refresh D.w G.r D.L D.M D.t x l
    have h₁ := Desk.P.report_time D.w D.M x
    have h₂ := Desk.P.refresh_time hx.length D.w G.r D.L D.M D.t l
    have h₃ := Desk.P.edits_time D.w G.r x.2 y.2 l
    have h₄ := P.refit_time (D.cfg G.r) x
    simp only [l,y,Size.cfg,Size.report,Size.cost,Forest.price,Forest.bill,hl.length] at *
    ring_nf at ht h₁ h₂ h₃ h₄ ⊢
    omega
end
end WM.Engine
