import WeightedMatching.Ruler.Cost
namespace WM.Ruler
open Sizing Layer Machine Machine.Code
open Tower (Profile Messages)
noncomputable section
abbrev Input := (Size × ℕ) × List ℕ × List Arc
abbrev State := Tower.Params × Tower.State
abbrev Output := State × Messages
abbrev Edit := State × Arc

def attach (p : Tower.Params) (y : Tower.TreeStep) : Output := ((p,y.1),y.2)
def run (D : ℕ) (u : Input) : Output :=
  let p := params D u.1.1 u.1.2
  attach p (Tower.init (height D) (height D) (depth D) (p,u.2))
def delete (D : ℕ) (u : Edit) : Output :=
  attach u.1.1 (Tower.remove (height D) (height D) (depth D) (u.1.1,u.1.2,u.2))

namespace P
def attach : Code ℝ (fun x : Tower.Params × Tower.TreeStep => Ruler.attach x.1 x.2) :=
  (arg.fst.pair arg.snd.fst).pair arg.snd.snd
def run (D : ℕ) : Code ℝ (Ruler.run D) :=
  (arg.fst.seq (params D)).extend ((arg.snd.pair
    ((arg.snd.pair arg.fst.snd).seq (Tower.P.init (height D) (height D) (depth D)))).seq attach)
def delete (D : ℕ) : Code ℝ (Ruler.delete D) :=
  (arg.fst.fst.pair ((arg.fst.fst.pair (arg.fst.snd.pair arg.snd)).seq
    (Tower.P.remove (height D) (height D) (depth D)))).seq attach
theorem run_time (D : ℕ) (a : Size) (N : ℕ) (vs : List ℕ) (l : List Arc) :
    (run D).time ((a,N),vs,l) ≤
      (Tower.P.init (height D) (height D) (depth D)).time (Ruler.params D a N,vs,l)+
      (800*D+150*a.2+14*N+323000)+50 := by
  have := params_time D a N
  unfold run attach; scalar_time; omega
theorem delete_time (D : ℕ) (x : State) (e : Arc) :
    (delete D).time (x,e) ≤ (Tower.P.remove (height D) (height D) (depth D)).time
      (x.1,x.2,e)+50 := by unfold delete attach; scalar_time; omega
end P

def initial (D : ℕ) (a : Size) (N : ℕ) := fee D a*N+50
def editCost (D : ℕ) (a : Size) := charge D a+50

structure Valid (D n L N : ℕ) (B : Base) (H : SetE) (x : State) (rs : Profile) (v : ℕ) : Prop where
  wide : Wide D n L
  limits : Limits B n L N
  params : x.1=Ruler.params D (n,L) N
  tree : Tower.Valid (bottom wide limits) N (depth D) H x.2 rs v

variable {D n L N v : ℕ} {B : Base} {H : SetE} {vs : List ℕ} {l : List Arc} {rs : Profile}
  {x : State} {e : Arc}

theorem open_tree (h : Wide D n L) (b : Limits B n L N) (hd : vs.Nodup) (hp : vs.toFinset=B.X)
    (hu : l.Nodup) (he : l.toFinset=B.E) :
    let u := (((n,L),N),vs,l)
    let y := run D u
    ∃ rs v, Valid D n L N B B.E y.1 rs v ∧ Tower.Changes B.X n (Tower.zeroes (depth D)) y.2 rs ∧
      (P.run D).time u+v ≤ initial D (n,L) N := by
  obtain ⟨rs,w,hy,ho,hk⟩ := Tower.init_spec (data h b hd hp hu he)
  rw [params_eq h b] at hy ho hk
  refine ⟨rs,w,⟨h,b,rfl,hy⟩,ho,?_⟩
  have := P.run_time D (n,L) N vs l
  have hh := enough h b
  change (Tower.P.init (height D) (height D) (depth D)).time _+w ≤ _ at hk
  unfold initial; omega

theorem Valid.remove (a : Valid D n L N B H x rs v) (he : e ∈ H) :
    let y := delete D (x,e)
    ∃ ps w, Valid D n L N B (H.erase e) y.1 ps w ∧ Tower.Changes B.X n rs y.2 ps ∧
      (P.delete D).time (x,e)+w ≤ v+editCost D (n,L) := by
  obtain ⟨ps,w,hy,ho,hk⟩ := a.tree.erase he
  rw [params_eq a.wide a.limits,← a.params] at hy ho hk
  refine ⟨ps,w,⟨a.wide,a.limits,a.params,hy⟩,ho,?_⟩
  have := P.delete_time D x e
  rw [charge_eq] at hk
  change (Tower.P.remove (height D) (height D) (depth D)).time _+w ≤ _ at hk
  unfold editCost; omega

theorem Valid.result (a : Valid D n L N B H x rs v) :
    Current B n H x.2.1 ∧ rs.length=depth D ∧ Tower.Nested B.X (id::rs) ∧
      Tower.Extends B H (id::rs) (Ruler.loss D (n,L)) := by
  obtain ⟨hl,hn,he⟩ := Tower.extension a.tree
  rw [loss_eq] at he
  exact ⟨a.tree.1,Nat.succ.inj hl,hn,he⟩
end
end WM.Ruler
