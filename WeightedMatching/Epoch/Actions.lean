import WeightedMatching.Epoch.Update
namespace WM.Epoch
open Stage Machine Machine.Code
open Layer (Base Arc)
open Canopy (height Device)
open Track (Scene)
open Wiring (Log)
noncomputable section

abbrev Fixed := Data × Trie.Mask
abbrev Action (σ T : Type) := (Fixed × Store (Core σ)) × T
abbrev Raise := (ℕ × Trie.Mask) × Device × Change
def Knows (c : Plan) (B : Base) (m : Trie.Mask) := ∀ i<2^c.n, Trie.member c.n m i ↔ i ∈ B.X
def Plan.fixed (c : Plan) (b : Delta.Prices) (m : Trie.Mask) : Fixed := (c.args b,m)
def choose (D : ℕ) (a : Raise) : Device × Flow.Changes :=
  let n := a.1.1; let x := a.2.1; let i := a.2.2.1; let r := a.2.2.2
  if Trie.member n a.1.2 i then (Canopy.raise D n x i r,[(Atlas.root (height D) n,r)])
  else (Canopy.outer D n x i r,[(i,r)])
def need (n : ℕ) (m : Trie.Mask) (x : Device) (i : ℕ) :=
  Trie.member n m i && !Partition.seen n x.1.2 i
def marked (B : Base) (a : Scene) (i : ℕ) :=
  if i ∈ B.X ∧ i ∉ a.Z then a.mark i else a
variable {A σ : Type}

def raise (D : ℕ) (P : Impl A σ) (a : Action σ Change) :=
  work D P ((a.1.1.1,a.1.2),choose D ((a.1.1.1.1.1,a.1.1.2),a.1.2.1.1.1,a.2))
def erase (D : ℕ) (P : Impl A σ) (a : Action σ Arc) :=
  let v := a.1.1.1
  let x := a.1.2.1
  let l := Wiring.clear v.1.2 a.2::a.1.2.2
  work D P ((v,x,l),Canopy.remove D v.1.1 x.1.1 a.2,[])
def mark (D : ℕ) (P : Impl A σ) (a : Action σ ℕ) :=
  let v := a.1.1.1
  let x := a.1.2.1.1.1
  if need v.1.1 a.1.1.2 x a.2 then
    work D P ((v,a.1.2),Canopy.light D v.1.1 x a.2,[])
  else a.1.2

namespace P
def choose (D : ℕ) : Code ℝ (Epoch.choose D) :=
  let n := arg.fst.fst
  let i := arg.snd.snd.fst
  let r := arg.snd.snd.snd
  let w := (n.pair (arg.fst.snd.pair i)).seq Trie.P.member
  let u := n.pair arg.snd
  let k := ((nat (height D)).pair n).seq Atlas.P.root
  branch w ((u.seq (Canopy.P.raise D)).pair ((k.pair r).binary (atom .nil) .cons))
    ((u.seq (Canopy.P.outer D)).pair (arg.snd.snd.binary (atom .nil) .cons))
def need : Code ℝ (fun a : (ℕ × Trie.Mask) × Device × ℕ => Epoch.need a.1.1 a.1.2 a.2.1 a.2.2) :=
  let w := (arg.fst.fst.pair (arg.fst.snd.pair arg.snd.snd)).seq Trie.P.member
  let v := (arg.fst.fst.pair (arg.snd.fst.fst.snd.pair arg.snd.snd)).seq Partition.P.seen
  w.binary (v.unary .negB) .andB
def raise (D : ℕ) (P : Impl A σ) : Code ℝ (Epoch.raise D P) :=
  let v := arg.fst.fst.fst
  let x := arg.fst.snd
  let z := ((v.fst.fst.pair arg.fst.fst.snd).pair (x.fst.fst.fst.pair arg.snd)).seq (choose D)
  ((v.pair x).pair z).seq (work D P)
def erase (D : ℕ) (P : Impl A σ) : Code ℝ (Epoch.erase D P) :=
  let v := arg.fst.fst.fst
  let x := arg.fst.snd.fst
  let z := (v.fst.fst.pair (x.fst.fst.pair arg.snd)).seq (Canopy.P.remove D)
  let l := ((v.fst.snd.pair arg.snd).seq Wiring.P.clear).binary arg.fst.snd.snd .cons
  ((v.pair (x.pair l)).pair (z.pair (atom .nil))).seq (work D P)
def mark (D : ℕ) (P : Impl A σ) : Code ℝ (Epoch.mark D P) :=
  let v := arg.fst.fst.fst
  let x := arg.fst.snd
  let u := x.fst.fst.fst.pair arg.snd
  let test := ((v.fst.fst.pair arg.fst.fst.snd).pair u).seq need
  let y := (v.fst.fst.pair u).seq (Canopy.P.light D)
  branch test (((v.pair x).pair (y.pair (atom .nil))).seq (work D P)) x

theorem need_time (n : ℕ) (m : Trie.Mask) (x : Device) (i : ℕ) :
    need.time ((n,m),x,i) ≤ 400*(n+1) := by
  have := Trie.P.member_time n m i; have := Partition.P.seen_time n x.1.2 i
  unfold need; scalar_time; omega
theorem raise_time (D : ℕ) (P : Impl A σ) (v : Data) (m : Trie.Mask) (x : Core σ)
    (l : Log) (i : ℕ) (r : ℝ) :
    let u : Raise := ((v.1.1,m),x.1.1,i,r)
    (raise D P).time (((v,m),x,l),i,r) ≤
      (choose D).time u+(work D P).time ((v,x,l),Epoch.choose D u)+100 := by
  unfold raise; scalar_time; omega
theorem erase_time (D : ℕ) (P : Impl A σ) (v : Data) (m : Trie.Mask) (x : Core σ)
    (l : Log) (e : Arc) :
    let u := Wiring.clear v.1.2 e::l
    let y := Canopy.remove D v.1.1 x.1.1 e
    (erase D P).time (((v,m),x,l),e) ≤
      (Canopy.P.remove D).time (v.1.1,x.1.1,e)+(work D P).time ((v,x,u),y,[])+180 := by
  have := Wiring.P.clear_time v.1.2 e; unfold erase; scalar_time; omega
theorem mark_time (D : ℕ) (P : Impl A σ) (v : Data) (m : Trie.Mask) (x : Core σ)
    (l : Log) (i : ℕ) :
    let y := Canopy.light D v.1.1 x.1.1 i
    (mark D P).time (((v,m),x,l),i) ≤
      (if Epoch.need v.1.1 m x.1.1 i then
        (Canopy.P.light D).time (v.1.1,x.1.1,i)+(work D P).time ((v,x,l),y,[]) else 0)+
          600*(v.1.1+1) := by
  have := need_time v.1.1 m x.1.1 i; unfold mark; scalar_time; split <;> omega
end P
end
end WM.Epoch
