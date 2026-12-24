import WeightedMatching.Cable.Addresses
namespace WM.Cable
open Machine Machine.Code
open Layer (Arc L R)
open Canopy (state Stack)
open Atlas (Chart addr)
noncomputable section
abbrev Params := (ℕ × ℕ) × Stack × Delta.Prices
abbrev Job := Params × Arc
abbrev Lookup := (ℕ × ℕ) × Stack × ℕ

def present (n i : ℕ) (x : Stack) (v : ℕ) := addr n i (Track.cur n (state x i) v)
def stored (n i : ℕ) (x : Stack) (v : ℕ) := addr n i (Track.held n (state x i) v)
def slots (n : ℕ) (x : Stack) (e : Arc) (i : ℕ) :=
  group (present n i x (L e)) (present n i x (R e)) (stored n i x (L e)) (stored n i x (R e))
def build (a : Params) (e : Arc) :=
  pin fixed (Delta.residual a.1.1 a.2.2 e)::flat a.1.2 (slots a.1.1 a.2.1 e)

theorem build_eq {C : Chart} (hc : C.Sound) {x : Stack}
    (hx : Canopy.Levels C.B C.k C.n C.h C.a C.p x) (p : Delta.Prices) {e : Arc} (he : e ∈ C.a.H) :
    build ((C.n,C.h),x,p) e=line C (Delta.price C.n p) e := by
  obtain ⟨hl,hr⟩ := C.B.ends _ (hc.sub he)
  change pin fixed _::flat C.h (slots C.n x e)=_
  rw [line,flat,flat]
  apply congrArg (List.cons (pin fixed (Delta.residual C.n p e)))
  apply List.flatMap_congr
  intro i hi; have h := hx i (List.mem_range.mp hi)
  simp only [slots,present,stored,h.cur hl,h.cur hr,h.held hl,h.held hr]; rfl

namespace P
def present : Code ℝ (fun a : Lookup => Cable.present a.1.1 a.1.2 a.2.1 a.2.2) :=
  let w := (arg.snd.fst.pair arg.fst.snd).seq Canopy.P.state
  let v := (arg.fst.fst.pair (w.pair arg.snd.snd)).seq Track.P.cur
  (arg.fst.fst.pair (arg.fst.snd.pair v)).seq Atlas.P.addr
def stored : Code ℝ (fun a : Lookup => Cable.stored a.1.1 a.1.2 a.2.1 a.2.2) :=
  let w := (arg.snd.fst.pair arg.fst.snd).seq Canopy.P.state
  let v := (arg.fst.fst.pair (w.pair arg.snd.snd)).seq Track.P.held
  (arg.fst.fst.pair (arg.fst.snd.pair v)).seq Atlas.P.addr
def group : Code ℝ (fun a : ℕ × ℕ × ℕ × ℕ => Cable.group a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  let c := ((arg.fst.seq cur).pair (arg.snd.fst.seq cur)).seq two
  let s := ((arg.snd.snd.fst.seq held).pair (arg.snd.snd.snd.seq held)).seq two
  c.append s
def slots : Code ℝ (fun a : Job × ℕ => Cable.slots a.1.1.1.1 a.1.1.2.1 a.1.2 a.2) :=
  let u := arg.fst.fst.fst.fst.pair arg.snd
  let x := arg.fst.fst.snd.fst
  let e := arg.fst.snd.fst
  let l := u.pair (x.pair e.snd.fst)
  let r := u.pair (x.pair e.snd.snd.fst)
  ((l.seq present).pair ((r.seq present).pair ((l.seq stored).pair (r.seq stored)))).seq group
def body : Code ℝ (fun a : Job => flat a.1.1.2 (Cable.slots a.1.1.1 a.1.2.1 a.2)) :=
  (arg.fst.fst.snd.seq range).flatMap slots
def build : Code ℝ (fun a : Job => Cable.build a.1 a.2) :=
  let u := arg.fst.fst.fst.pair arg.fst.snd.snd
  let x := (u.pair arg.snd).seq Delta.P.residual
  (((nat fixed).pair x).seq pin).binary body .cons
end P
end
end WM.Cable
