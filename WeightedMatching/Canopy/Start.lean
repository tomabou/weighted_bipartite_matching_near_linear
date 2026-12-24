import WeightedMatching.Canopy.Update
namespace WM.Canopy
open Route.Refine Finset Machine Machine.Code
open Layer (Base Arc)
open Track (Scene Place)
open Partition (Config)
noncomputable section

abbrev Start := Ruler.Input × Save.Gains
def firstInfo (n : ℕ) (t : Ruler.State) (g : Save.Gains) := Partition.config n t.2.1 .empty g
def start (D : ℕ) (a : Start) : Device :=
  let u := Ruler.run D a.1
  let vs := a.1.2.1
  ((u.1,.empty),a.2,init (height D) (firstInfo a.1.1.1.1 u.1 a.2) vs (Tower.leaves vs::u.2))

namespace P
def start (D : ℕ) : Code ℝ (Canopy.start D) :=
  (arg.fst.seq (Ruler.P.run D)).extend (
    let t := arg.snd.fst
    let vs := arg.fst.fst.snd.fst
    let z := arg.fst.fst.fst.fst.fst
    let g := arg.fst.snd
    let u := (z.pair t.snd.fst).pair ((atom .empty).pair g)
    let m := (vs.seq Tower.P.leaves).binary arg.snd.snd .cons
    let x := ((nat (height D)).pair u).pair (vs.pair m)
    (t.pair (atom .empty)).pair (g.pair (x.seq init)))
theorem start_time (D : ℕ) (a : Ruler.Input) (g : Save.Gains) :
    let u := Ruler.run D a
    (start D).time (a,g) ≤ (Ruler.P.run D).time a+
      init.time ((height D,firstInfo a.1.1.1 u.1 g),a.2.1,Tower.leaves a.2.1::u.2)+
        500*(D+a.2.1.length+1) := by
  have := Tower.P.leaves_time a.2.1
  unfold start firstInfo Partition.config; scalar_time; rw [nat_time,height,Ruler.depth]; omega
end P

variable {B : Base} {k n D N : ℕ} {vs : List ℕ} {l : List Arc}
theorem start_spec (hw : Ruler.Wide D n k) (hb : Ruler.Limits B n k N)
    (hd : vs.Nodup) (he : vs.toFinset=B.X) (hl : l.Nodup) (hu : l.toFinset=B.E) (g : Save.Gains) :
    let a := ((((n,k),N),vs,l),g)
    ∃ q w, Opened B D n k N (Scene.initial B g) vs q w (start D a) ((P.start D).time a) := by
  let a : Ruler.Input := (((n,k),N),vs,l)
  let u := Ruler.run D a
  obtain ⟨rs,v,hv,ht,hc⟩ := Ruler.open_tree hw hb hd he hl hu
  have ha : Track.Context B n (Scene.initial B g) (firstInfo n u.1 g) :=
    ⟨⟨rfl,empty_subset _,Partition.knows_empty _ _,hv.result.1⟩,rfl⟩
  have ht' := Tower.Changes.cons (Tower.leaf_trace hb.vertices hb.nonempty hd he).2 ht
  obtain ⟨q,hq,ho⟩ := init_spec hb ha hd he ht' (by rw [List.length_cons,hv.result.2.1])
  refine ⟨q,v,⟨⟨⟨rs,hv,hq⟩,ho.valid,Partition.knows_empty _ _,rfl⟩,ho.frame,?_,?_⟩⟩
  · have hm : B.X.card ≤ N := (Nat.le_add_right _ _).trans hb.cover
    have hn : vs.length ≤ N := by rw [← List.toFinset_card_of_nodup hd,he]; exact hm
    have := seed_score hb (hm.trans (hw.room hb.max).le) vs (height D)
    have hi := P.start_time D a g
    have hj := ho.localCost
    simp only [start,u,a,charge,launchCost,height] at hi hj this ⊢; omega
  · have hs := ho.childCost; rw [seed_credit] at hs
    exact Nat.eq_zero_of_le_zero hs
end
end WM.Canopy
