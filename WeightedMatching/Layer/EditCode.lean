import WeightedMatching.Layer.Edit
namespace WM.Layer.P
open Machine Machine.Code Route.Refine
open Route.Patch (Batch)
noncomputable section
def maps : Code ℝ Layer.maps := arg.fst.fst.pair arg.snd.snd.fst
def erase : Code ℝ (fun u : Scale × State × Arc => Layer.erase u.1 u.2.1 u.2.2) :=
  let m := arg.snd.fst.seq maps
  let i := (arg.fst.pair (m.pair (arg.snd.snd.seq lhs))).seq high
  let l := ((arg.fst.pair (m.pair i)).pair (arg.snd.snd.binary (atom .nil) .cons)).seq expand
  arg.snd.fst.fst.pair (i.pair ((atom .none).pair (l.pair (atom .nil))))
def updated : Code ℝ (fun u : ℕ × Maps × Notice × ℕ => Layer.updated u.1 u.2.1 u.2.2.1 u.2.2.2) :=
  let m := arg.snd.fst
  let b := arg.snd.snd.fst
  ((arg.fst.pair (m.fst.pair (b.snd.fst.pair b.snd.snd))).seq Route.Refine.P.assign).pair
    ((arg.fst.pair (m.snd.pair (b.snd.fst.pair arg.snd.snd.snd))).seq Trie.P.store)
def info : Code ℝ Layer.info :=
  let b := arg.fst.snd
  let n := arg.fst.fst.fst.fst.snd.fst
  ((n.pair ((arg.fst.fst.snd.seq maps).pair (b.pair arg.snd))).seq updated).pair
    ((n.pair (arg.fst.fst.fst.snd.pair b.snd.snd)).seq select)
def patch : Code ℝ (fun u : Editing × Info => Layer.patch u.1 u.2) :=
  let θ := arg.fst.fst.fst.fst.fst.fst.snd
  let a := arg.fst.fst.fst.fst.fst.snd
  let x := arg.fst.fst.fst.snd
  let m := x.seq maps
  let b := arg.fst.fst.snd
  let i := arg.fst.snd
  let l := arg.snd.snd.snd
  let r := (a.pair (m.pair l)).seq amount
  let c := (θ.binary arg.snd.snd.fst .mulI).binary
    (((nat 2).binary ((atom .oneI).binary θ .plusI) .mulI).binary r .mulI) .plusI
  let y := (b.fst.pair (b.snd.fst.pair (b.snd.snd.len.pair c))).unary .some
  let u := arg.snd.fst.fst.pair ((a.fst.pair (x.fst.snd.pair b)).seq Route.Refine.P.revise)
  u.pair (i.pair (y.pair ((((a.pair (m.pair i)).pair l).seq expand).pair
    (((a.pair (arg.snd.fst.pair i)).pair l).seq expand))))
def shift : Code ℝ Layer.shift :=
  let n := arg.fst.fst.fst.snd.fst
  let t := arg.fst.snd.snd.snd.fst
  (arg.pair ((n.pair (t.pair arg.snd.fst)).seq Route.Refine.P.read)).seq (info.extend patch)
def execute (g d : ℕ) : Code ℝ (fun a : Task × Proposal => Layer.execute g d a.1 a.2) :=
  (((arg.fst.fst.fst.fst.pair arg.snd.fst.snd).pair (arg.fst.snd.snd.pair arg.snd.snd)).seq
    (Route.Patch.P.step g d)).extend ((arg.fst.snd.fst.pair arg.snd.fst).pair arg.snd.snd)
def removeOne (g d : ℕ) : Code ℝ (Layer.removeOne g d) :=
  (arg.fst.pair ((arg.fst.fst.fst.snd.pair (arg.fst.snd.pair arg.snd)).seq erase)).seq (execute g d)
def splitOne (g d : ℕ) : Code ℝ (Layer.splitOne g d) :=
  (arg.fst.pair shift).seq (execute g d)

theorem maps_time (x : State) : maps.time x ≤ 15 := by unfold maps; scalar_time; omega
theorem erase_time (a : Scale) (x : State) (e : Arc) :
    erase.time (a,x,e) ≤ 4000*(a.1+a.2.1+1)*Route.Patch.work (Layer.erase a x e).2.2 := by
  have := maps_time x
  have := high_time a (Layer.maps x) (L e)
  have := expand_time (a,Layer.maps x,Layer.high a (Layer.maps x) (L e)) [e]
  unfold erase lhs Layer.erase L src at *
  scalar_time; simp only [Route.Patch.work,Route.Patch.increase,Route.Patch.credit,Option.elim_none,
    List.length_cons,List.length_nil] at *
  ring_nf at *; omega
theorem updated_time (n i : ℕ) (m : Maps) (b : Notice) :
    updated.time (n,m,b,i) ≤ 300*(n+1)*(b.2.2.length+1) := by
  have := Route.Refine.P.assign_time n m.1 b.2.1 b.2.2
  have := Trie.P.store_time n m.2 b.2.1 i
  unfold updated; scalar_time; ring_nf at *; omega
theorem info_time (a : Task) (b : Notice) (i : ℕ) :
    let n := a.1.1.2.1
    info.time ((a,b),i) ≤ select.time (n,a.1.2,b.2.2)+300*(n+1)*(b.2.2.length+1)+100 := by
  have := updated_time a.1.1.2.1 i (Layer.maps a.2) b
  have := maps_time a.2
  unfold info; scalar_time; omega
theorem patch_time (a : Task) (b : Notice) (i : ℕ) (v : Info) :
    let p := a.1.1.2
    let r := (Layer.patch ((a,b),i) v).2.2
    patch.time (((a,b),i),v) ≤ 5000*(p.1+p.2.1+1)*(b.2.2.length+v.2.2.length+Route.Patch.work r) := by
  have := maps_time a.2
  have := Route.Refine.P.revise_time a.1.1.2.1 a.2.1.2 b
  have := amount_time a.1.1.2 (Layer.maps a.2) v.2.2
  have := expand_time (a.1.1.2,Layer.maps a.2,i) v.2.2
  have := expand_time (a.1.1.2,v.1,i) v.2.2
  have := len_le (W := ℝ) (l := fun x : Editing × Info => x.1.1.2.2.2)
    arg.fst.fst.snd.snd.snd (((a,b),i),v)
  simp only [patch,Layer.patch,Route.Patch.work,Route.Patch.increase,nat_time,arg,fst,snd,binary,
    time_seq,time_pair,unary,time_atom,WM.Machine.Op.steps] at *
  ring_nf at *; omega

end
end WM.Layer.P
