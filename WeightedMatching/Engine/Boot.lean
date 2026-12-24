import WeightedMatching.Engine.Connect
namespace WM.Engine
open Root Machine Machine.Code
open Stage (Store Impl Fees)
noncomputable section
variable {A σ : Type}
abbrev Input (A : Type) := Cfg × A × ListE × ListE

def boot (h : ℕ) (P : Impl A σ) (i : Input A) : Memory σ h :=
  let c := i.1
  let z := graph c.2.1.2 i.2.2.2
  let g := initial c.1.1 c.2.1.2 i.2.2.1 z
  let x := P.start.fn (i.2.1,[],g,z)
  let y := Desk.start c.1.2 c.2.1.2 c.2.1.1 h c.2.2.2.2.2 i.2.2.2
  connect c x y

namespace P
def boot (h : ℕ) (P : Impl A σ) : Code ℝ (Engine.boot h P) :=
  ((arg.fst.snd.fst.snd.pair arg.snd.snd.snd).seq Root.P.graph).extend
    (let c := arg.fst.fst
     let r := c.snd.fst.snd
     let g := (c.fst.fst.pair (r.pair (arg.fst.snd.snd.fst.pair arg.snd))).seq Root.P.initial
     let x := (arg.fst.snd.fst.pair ((atom .nil).pair (g.pair arg.snd))).seq P.start.code
     let y := (c.fst.snd.pair (r.pair (c.snd.fst.fst.pair
       (c.snd.snd.snd.snd.snd.pair arg.fst.snd.snd.snd)))).seq (Desk.P.start h)
     (c.pair (x.pair y)).seq (connect σ h))

theorem boot_time (h : ℕ) (P : Impl A σ) (c : Cfg) (a : A) (m l : ListE) :
    let z := graph c.2.1.2 l
    let g := initial c.1.1 c.2.1.2 m z
    let d := (a,[],g,z)
    let r := (c.1.2,c.2.1.2,c.2.1.1,c.2.2.2.2.2,l)
    (boot h P).time (c,a,m,l) ≤ P.start.code.time d +
      (connect σ h).time (c,P.start.fn d,Desk.start c.1.2 c.2.1.2 c.2.1.1 h c.2.2.2.2.2 l) +
      Root.P.graph.time (c.2.1.2,l) + Root.P.initial.time (c.1.1,c.2.1.2,m,z) +
      (Desk.P.start h).time r + 250 := by
  unfold boot; scalar_time; omega
end P

variable {D : Size} {G : Graph} {f : Fees} {P : Impl A σ} {a : A} {R : Stage.Inv σ}
  {m : ListE}

theorem Ready.boot (e : Ready D G f P a R) (hp : Perfect G m) :
    let i := (D.cfg G.r,a,m,G.edges)
    ∃ v, Live D G R 0 0 (boot D.h P i) v ∧ (Engine.P.boot D.h P).time i + D.credit v ≤ D.initial f := by
  let z := graph G.r G.edges
  let g := initial D.n G.r m z
  let S := Scale.State.start (Scale.bipartite G)
  have hc : D.account G 0 0 S Batch.initial := Batch.initial_account e.setup
  have hv := (hc.reach.invariant e.setup).valid
  obtain ⟨k,_,ho⟩ := e.existsSpec
  have hd := ho.start (s:=Forest.base) (e.layout.allowed hv) (graph_lists e.layout.simple)
    (fun _ _ _ => rfl) g []
  have hx := Desk.Rep.start e.places D.b D.h D.t
  obtain ⟨s,v,hs,hy,ht⟩ := attach (D:=D) e.ports hx hd
  refine ⟨v,⟨S,_,s,g,hc,hy,e.layout.initial hp,hs⟩,?_⟩
  have hz := Root.P.graph_time G.r G.edges
  have hg := Root.P.initial_time D.n G.r m z
  have hu := Desk.P.start_time D.w G.r D.b D.h D.t G.edges
  have ha := Engine.P.boot_time D.h P (D.cfg G.r) a m G.edges
  have he := e.edges
  have hm := hp.toMatching.length_le_edges.trans he
  have hl : z.length=G.edges.length := by rw [show z=graph G.r G.edges from rfl,graph,List.length_map]
  rw [hl] at hg
  have hi := Nat.mul_le_mul_left (2000*(D.n+1)) (Nat.add_le_add_right (Nat.add_le_add hm he) 1)
  have hj := Nat.mul_le_mul_left (Forest.fee D.w D.b D.h+231*D.w+520) (Nat.add_le_add_right he 1)
  simp only [z,g,Size.cfg,Size.initial,Size.limits,Size.t,Size.credit,Size.cost,Forest.bill] at *
  ring_nf at ht hz hg hu ha hi hj ⊢
  omega
end
end WM.Engine
