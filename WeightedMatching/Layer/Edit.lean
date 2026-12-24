import WeightedMatching.Layer.CopyCode

namespace WM.Layer
open Finset Route.Refine Route.Cut
open Route (Verts)
open Route.Block (Board Param)
open Route.Patch (Batch)
noncomputable section
abbrev Local := Labels × Directory
abbrev State := Local × Board
abbrev Environment := (Param × Scale) × Index
abbrev Step := State × List Notice
abbrev Proposal := Local × ℕ × Batch
abbrev Task := Environment × State
abbrev Editing := (Task × Notice) × ℕ
abbrev Info := Maps × ℕ × List Arc

def maps (x : State) : Maps := (x.1.1,x.2.2.1)
def Model.env (G : Model) (t : Index) : Environment := ((G.a.index,G.param),t)
def Model.funds (G : Model) (x : State) := G.a.bank x.2
def Model.totalMass (G : Model) (x : State) := G.a.volume x.2
def Model.potential (G : Model) (x : State) := G.a.potential x.2

def erase (a : Scale) (x : State) (e : Arc) : Proposal :=
  let i := high a (maps x) (L e)
  (x.1,i,none,expand (a,maps x,i) [e],[])
def updated (n : ℕ) (m : Maps) (b : Notice) (i : ℕ) : Maps :=
  (assign n m.1 b.2.1 b.2.2,Trie.put n m.2 (b.2.1,i))
def info (u : Editing) : Info :=
  let n := u.1.1.1.1.2.1
  (updated n (maps u.1.1.2) u.1.2 u.2,select n u.1.1.1.2 u.1.2.2.2)
def patch (u : Editing) (d : Info) : Proposal :=
  let θ := u.1.1.1.1.1.2
  let a := u.1.1.1.1.2
  let x := u.1.1.2
  let b := u.1.2
  let c := θ*d.2.1+2*(1+θ)*amount a (maps x) d.2.2
  ((d.1.1,revise a.1 x.1.2 b),u.2,some (b.1,b.2.1,b.2.2.length,c),
    expand (a,maps x,u.2) d.2.2,expand (a,d.1,u.2) d.2.2)
def shift (u : Task × Notice) : Proposal :=
  let i := Route.Refine.read u.1.1.1.2.1 u.1.2.2.2.1 u.2.1
  patch (u,i) (info (u,i))
def execute (g d : ℕ) (x : Task) (u : Proposal) : Step :=
  let y := Route.Patch.step g d ((x.1.1.1,u.1.2),x.2.2,u.2)
  ((u.1,y.1),y.2)
def removeOne (g d : ℕ) (a : Task × Arc) :=
  execute g d a.1 (erase a.1.1.1.2 a.1.2 a.2)
def splitOne (g d : ℕ) (a : Task × Notice) :=
  execute g d a.1 (shift a)

structure Rep (G : Model) (H : SetE) (r s : Owners) (x : State) : Prop where
  labels : LabelsOK G.a.n G.X r x.1.1
  fibers : Route.Refine.Index G.a.n G.X r x.1.2
  board : Route.Block.Valid G.a (G.world r H) s x.2 []
  support : Route.Tally.Fit G.a.n (names G.X r)

variable {G : Model} {H : SetE} {r q s : Owners} {t : Index} {x : State}
  {b : Notice} {e : Arc} {n : ℕ}

theorem Rep.exact (h : Rep G H r s x) : Exact G r s (maps x) := ⟨h.labels,h.board.labels⟩

def ValidEdit (G : Model) (H : SetE) (r s : Owners) (U : SetE) (q p : Owners)
    (k : ℕ) (u : Proposal) :=
  LabelsOK G.a.n G.X q u.1.1 ∧ Route.Refine.Index G.a.n G.X q u.1.2 ∧
  Route.Tally.Fit G.a.n (names G.X q) ∧ Route.Patch.work u.2.2 ≤ k ∧
  Route.Patch.Transition G.a (G.world r H) s (G.world q U) p u.2.1 u.2.2

theorem erase_ok (h : Rep G H r s x) (hs : H ⊆ G.E) (he : e ∈ H) :
    ValidEdit G H r s (H.erase e) r s (lost G.copies r e+1) (erase G.param x e) := by
  have hl : ListOf G r s (s (r (L e))) {e} (expand (G.param,maps x,s (r (L e))) [e]) :=
    h.exact.expand (by simp) (by simp) ((singleton_subset_iff.mpr he).trans hs) _
  simp only [erase,h.exact.high (G.ends _ (hs he)).1]
  exact ⟨h.labels,h.fibers,h.support,delete_work hs he hl,remove hs he hl⟩

theorem shift_ok (h : Rep G H r s x) (ht : Current G.toBase G.a.n H t)
    (hc : Change G.X G.a.n r b q) :
    ValidEdit G H r s H q (up s b) (payMove G H r s q (moved b)) (shift ((G.env t,x),b)) := by
  let y := updated G.a.n (maps x) b (s b.1)
  let l := select G.a.n t b.2.2
  obtain ⟨hsize,hn,he⟩ := ht.select hc.distinct hc.subX
  have hh : l.1=volume G.weight (moved b) := by
    rw [G.weight_eq,moved,List.toFinset_card_of_nodup hc.distinct]; exact hsize
  have hx : Exact G q (up s b) y :=
    ⟨h.labels.update ht.vertices hc,labels hc s h.support h.board.labels⟩
  have hs : touch H (moved b) ⊆ G.E := (touch_sub ..).trans ht.sub
  have ha := h.exact.amount hn he hs
  have hl := h.exact.expand hn he hs (s b.1)
  have hk := hx.expand hn he hs (s b.1)
  have hu : shift ((G.env t,x),b) =
      ((y.1,revise G.a.n x.1.2 b),s b.1,some (born G H r s b),
        expand (G.param,maps x,s b.1) l.2,expand (G.param,y,s b.1) l.2) := by
    have hi : Route.Refine.read G.param.1 x.2.2.1 b.1=s b.1 := h.board.labels _ hc.old
    simp only [shift,Model.env,hi,patch,info]
    change ((y.1,revise G.a.n x.1.2 b),s b.1,some (b.1,b.2.1,b.2.2.length,
      G.a.θ*l.1+2*(1+G.a.θ)*amount G.param (maps x) l.2),_,_) = _
    rw [hh,show amount G.param (maps x) l.2=_ from ha]; rfl
  rw [hu]
  exact ⟨hx.points,h.fibers.revise h.support hc,fit_next hc h.support,move_work hc ht.sub hl hk,
    move hc ht.sub h.support hl hk⟩

end
end WM.Layer
