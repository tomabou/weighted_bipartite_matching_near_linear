import WeightedMatching.Canopy.Device
namespace WM.Canopy
open Route.Refine Finset Machine Machine.Code
open Layer (Base Arc)
open Track (Scene Place)
open Partition (Config)
noncomputable section

abbrev Update (A : Type) := ℕ × Device × A
def light (D n : ℕ) (x : Device) (i : ℕ) : Device :=
  ((x.1.1,Partition.light n x.1.2 i),x.2.1,mark (height D) n x.2.1 x.2.2 i)
def raise (D n : ℕ) (x : Device) (i : ℕ) (r : ℝ) : Device :=
  (x.1,Save.addGain n x.2.1 i r,shift (height D) n x.2.2 i r)
def setUp (n : ℕ) (x : Device) (t : Ruler.State) := Partition.config n t.2.1 x.1.2 x.2.1
def remove (D n : ℕ) (x : Device) (e : Arc) : Device :=
  let u := Ruler.delete D (x.1.1,e)
  ((u.1,x.1.2),x.2.1,delete (height D) (setUp n x u.1) e x.2.2 ([]::u.2))

namespace P
def light (D : ℕ) : Code ℝ (fun a : Update ℕ => Canopy.light D a.1 a.2.1 a.2.2) :=
  let x := arg.snd.fst
  let g := x.snd.fst
  let u := (arg.fst.pair (x.fst.snd.pair arg.snd.snd)).seq Partition.P.light
  let v := ((nat (height D)).pair (arg.fst.pair g)).pair (x.snd.snd.pair arg.snd.snd)
  (x.fst.fst.pair u).pair (g.pair (v.seq mark))
def raise (D : ℕ) : Code ℝ (fun a : Update (ℕ × ℝ) => Canopy.raise D a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  let x := arg.snd.fst
  let u := (arg.fst.pair (x.snd.fst.pair arg.snd.snd)).seq Save.P.addGain
  let v := ((nat (height D)).pair arg.fst).pair (x.snd.snd.pair arg.snd.snd)
  x.fst.pair (u.pair (v.seq shift))
def remove (D : ℕ) : Code ℝ (fun a : Update Arc => Canopy.remove D a.1 a.2.1 a.2.2) :=
  ((arg.snd.fst.fst.fst.pair arg.snd.snd).seq (Ruler.P.delete D)).extend (
    let x := arg.fst.snd.fst
    let t := arg.snd.fst
    let g := x.snd.fst
    let z := x.fst.snd
    let u := (arg.fst.fst.pair t.snd.fst).pair (z.pair g)
    let m := (atom .nil).binary arg.snd.snd .cons
    let v := ((nat (height D)).pair (u.pair arg.fst.snd.snd)).pair (x.snd.snd.pair m)
    (t.pair z).pair (g.pair (v.seq delete)))

theorem light_time (D n : ℕ) (x : Device) (i : ℕ) :
    (light D).time (n,x,i) ≤ mark.time ((height D,n,x.2.1),x.2.2,i)+1000*(n+D+1) := by
  have := Partition.P.light_time n x.1.2 i
  unfold light; scalar_time; rw [nat_time,height,Ruler.depth]; omega
theorem raise_time (D n : ℕ) (x : Device) (i : ℕ) (r : ℝ) :
    (raise D).time (n,x,i,r) ≤ shift.time ((height D,n),x.2.2,i,r)+1000*(n+D+1) := by
  have := Save.P.addGain_time n x.2.1 i r
  unfold raise; scalar_time; rw [nat_time,height,Ruler.depth]; omega
theorem remove_time (D n : ℕ) (x : Device) (e : Arc) :
    let u := Ruler.delete D (x.1.1,e)
    (remove D).time (n,x,e) ≤ (Ruler.P.delete D).time (x.1.1,e)+
      delete.time ((height D,setUp n x u.1,e),x.2.2,[]::u.2)+1000*(n+D+1) := by
  unfold remove setUp Partition.config; scalar_time; rw [nat_time,height,Ruler.depth]; omega
end P

variable {B : Base} {D n k N i v : ℕ} {a : Scene} {p : Ladder} {x : Device} {e : Arc}
namespace Valid
variable (hx : Valid B D n k N a p x v)
include hx
theorem light (hi : i ∈ B.X) (hz : i ∉ a.Z) :
    ∃ q, Changed B D n k N a p v (a.mark i) q v 1 (Canopy.light D n x i) ((P.light D).time (n,x,i)) := by
  obtain ⟨q,hh,ho⟩ := hx.levels.mark hx.limits hi hz hx.fits
  obtain ⟨rs,ha,he⟩ := hx.tree
  have ht := P.light_time D n x i
  have := ho.localCost; have := ho.childCost
  simp only [Canopy.light,hx.gains] at ht ⊢
  exact ⟨q,⟨⟨⟨rs,ha,(same_profile _ hh).trans he⟩,ho.valid,hx.marks.light hx.limits.vertices hi,rfl⟩,
    ho.frame,by simp only [charge,assembleCost]; omega,by rw [mul_one]; exact ho.childCost⟩⟩
theorem raise (hi : i ∈ B.X) (r : ℝ) :
    Changed B D n k N a p v (a.shift n i r) p v 0 (Canopy.raise D n x i r) ((P.raise D).time (n,x,i,r)) := by
  have ho := hx.levels.shift hi r
  have ht := P.raise_time D n x i r
  have := ho.localCost
  simp only [Canopy.raise,hx.gains]
  exact ⟨⟨hx.tree,ho.valid,hx.marks,rfl⟩,ho.frame,by simp only [charge,assembleCost]; omega,
    by rw [mul_zero]; exact ho.childCost⟩
theorem remove (he : e ∈ a.H) :
    ∃ q w, Changed B D n k N a p v (a.erase e) q w 0 (Canopy.remove D n x e)
      ((P.remove D).time (n,x,e)) := by
  obtain ⟨rs,ha,hh⟩ := hx.tree
  let u := Ruler.delete D (x.1.1,e)
  obtain ⟨qs,w,hq,hm,ht⟩ := ha.remove he
  have hc : Track.Context B n (a.erase e) (setUp n x u.1) :=
    ⟨⟨rfl,hx.zero.marks,hx.marks,hq.result.1⟩,hx.gains⟩
  have hw : Tower.Changes B.X n (profile (height D) p) ([]::u.2) (id::qs) := by
    rw [hh]; exact .cons (Trace.refl ..) hm
  obtain ⟨q,hu,ho⟩ := hx.levels.delete hx.limits hc he hw (by rw [List.length_cons,hq.result.2.1]; rfl)
  have hs := P.remove_time D n x e
  have hj := ho.localCost
  refine ⟨q,w,⟨⟨⟨qs,hq,hu⟩,ho.valid,hx.marks,hx.gains⟩,ho.frame,?_,?_⟩⟩
  · simp only [charge,assembleCost,Canopy.remove,u] at hs hj ⊢; omega
  · rw [mul_zero]; exact ho.childCost
end Valid
end
end WM.Canopy
