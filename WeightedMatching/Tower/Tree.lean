import WeightedMatching.Tower.Leaves
namespace WM.Tower
open Layer Route.Refine Finset Machine Machine.Code
open Route.Patch (only)
noncomputable section
abbrev Params := Route.Block.Param × Layer.Scale
abbrev State := Layer.Index × Stack
abbrev TreeStep := State × Messages
abbrev Input := Params × List ℕ × List Arc
abbrev Edit := Params × State × Arc
def params (G : Model) : Params := (G.a.index,G.param)
def collect (t : Layer.Index) (z : Output) : TreeStep := ((t,z.1),z.2)
def init (g d h : ℕ) (x : Input) : TreeStep :=
  let t := build x.1.2.1 x.2.2
  collect t (beginAll g d h (((x.1,t),first x.2.1,x.2.1,x.2.2.length),leaves x.2.1))
def remove (g d h : ℕ) (x : Edit) : TreeStep :=
  let t := hide x.1.2.1 x.2.1.1 x.2.2
  collect t (deleteAll g d h (((x.1,t),x.2.1.2),x.2.2,[]))

def Valid (G : Model) (N h : ℕ) (H : SetE) (x : State) (rs : Profile) (v : ℕ) :=
  Current G.toBase G.a.n H x.1 ∧ ∃ d, Held N H G h id d x.2 rs v ∧ small G N H id d
def prepare (G : Model) (N h : ℕ) := initialCost G N h+2000*(G.a.n+1)*(N+1)
def charge (G : Model) (h : ℕ) := overhead G h+500*(G.a.n+1)

namespace P
def collect : Code ℝ (fun a : Layer.Index × Output => Tower.collect a.1 a.2) :=
  (arg.fst.pair arg.snd.fst).pair arg.snd.snd
def init (g d h : ℕ) : Code ℝ (Tower.init g d h) :=
  let t := (arg.fst.snd.fst.pair arg.snd.snd).seq Layer.P.build
  let vs := arg.fst.snd.fst
  let a := ((arg.fst.fst.pair arg.snd).pair ((vs.seq first).pair (vs.pair arg.fst.snd.snd.len))).pair
    (vs.seq leaves)
  t.extend ((arg.snd.pair (a.seq (beginAll g d h))).seq collect)
def remove (g d h : ℕ) : Code ℝ (Tower.remove g d h) :=
  let t := (arg.fst.snd.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq Layer.P.hide
  let a := ((arg.fst.fst.pair arg.snd).pair arg.fst.snd.fst.snd).pair
    (arg.fst.snd.snd.pair (atom .nil))
  t.extend ((arg.snd.pair (a.seq (deleteAll g d h))).seq collect)

theorem init_time (G : Model) (h : ℕ) (vs : List ℕ) (l : List Arc) :
    let t := build G.a.n l
    (init G.a.g G.a.d h).time (params G,vs,l) ≤ (beginAll G.a.g G.a.d h).time
      ((G.env t,Tower.first vs,vs,l.length),Tower.leaves vs)+
      1400*(G.a.n+1)*(vs.length+l.length+1) := by
  have := Layer.P.build_time G.a.n l
  have := leaves_time vs
  have := (arg (Γ:=Input × Layer.Index) (W:=ℝ)).fst.snd.snd.len_le
    ((params G,vs,l),build G.a.n l)
  simp only [init,params,Model.env,Model.param,first,Tower.first,collect,fst,snd,arg,binary,extend,
    time_atom,WM.Machine.Op.steps,time_seq,time_pair] at *
  ring_nf at *; omega
theorem remove_time (G : Model) (h : ℕ) (x : State) (e : Arc) :
    let t := hide G.a.n x.1 e
    (remove G.a.g G.a.d h).time (params G,x,e) ≤
      (deleteAll G.a.g G.a.d h).time ((G.env t,x.2),e,[])+500*(G.a.n+1) := by
  have := Layer.P.hide_time G.a.n x.1 e
  simp only [remove,params,Model.env,Model.param,collect,fst,snd,arg,extend,time_atom,WM.Machine.Op.steps,time_seq,time_pair]
  omega
end P

end
end WM.Tower
