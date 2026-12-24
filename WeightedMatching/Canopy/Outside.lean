import WeightedMatching.Canopy.Start
namespace WM.Track
open Layer (Base)
open Route.Refine Finset
noncomputable section
variable {B : Base} {k n v : ℕ} {a : Scene} {p : Place} {x : State}

theorem Valid.outside (h : Valid B k n a p x) (hv : v<2^n) (ho : v ∉ B.X) (d : ℝ) :
    Done B k n a p (a.shift n v d) p (rate n) 0 (x,nil) 0 := by
  have hu (U : Route.Verts) (hs : U ⊆ B.X) :
      Save.amount n (a.shift n v d).g U=Save.amount n a.g U := by
    have hf : Route.Tally.Fit n U := fun _ hm => h.shelf.fit _ (hs hm)
    rw [Scene.shift,Save.amount_add hf hv,if_neg (fun hm => ho (hs hm)),add_zero]
  have hd (i : ℕ) :
      Partition.data B n a.H a.Z p.r (a.shift n v d).g i=Partition.data B n a.H a.Z p.r a.g i := by
    rw [Partition.data,Partition.data,hu _ (fun _ hm => (mem_fiber.mp hm).1)]
  have hc (i : ℕ) := hu _ (h.cache.rows i).sub
  have hr := reflexive B n a p
  refine ⟨⟨⟨h.rows.labels,h.rows.index,h.rows.fit,?_⟩,h.cache,
    ⟨h.shelf.fit,h.shelf.proper,?_,h.shelf.bounds,h.shelf.back⟩,h.sub,h.marks⟩,
    ⟨hr.toFits,hr.more,hr.owner,?_,hr.sparse,hr.moved⟩,by simp,by simp; exact le_rfl⟩
  · intro i hi; exact (h.rows.rows i hi).trans (hd _).symm
  · intro i hi; rw [Save.ready,hc]; exact h.shelf.exact i hi
  · intro i _
    change (Partition.data B n a.H a.Z p.r (a.shift n v d).g i,Save.amount n (a.shift n v d).g
      (p.c i).1,(p.c i).2)=_
    rw [hd,hc]; rfl
end
end WM.Track

namespace WM.Canopy
open Layer (Base)
open Track (Scene)
open Machine Machine.Code
noncomputable section

def quiet (h : ℕ) (x : Stack) := tab h fun i => (state x i,Track.nil)
def outer (D n : ℕ) (x : Device) (i : ℕ) (r : ℝ) : Device :=
  (x.1,Save.addGain n x.2.1 i r,quiet (height D) x.2.2)

namespace P
def quietAt : Code ℝ (fun a : (ℕ × Stack) × ℕ => (Canopy.state a.1.2 a.2,Track.nil)) :=
  ((arg.fst.snd.pair arg.snd).seq state).pair Track.P.emptyLog
def quiet : Code ℝ (fun a : ℕ × Stack => Canopy.quiet a.1 a.2) := arg.fst.tabulate quietAt
def outer (D : ℕ) : Code ℝ (fun a : Update (ℕ × ℝ) => Canopy.outer D a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  let x := arg.snd.fst
  let u := (arg.fst.pair (x.snd.fst.pair arg.snd.snd)).seq Save.P.addGain
  x.fst.pair (u.pair (((nat (height D)).pair x.snd.snd).seq quiet))
theorem quietAt_time (h : ℕ) (x : Stack) (i : ℕ) : quietAt.time ((h,x),i) ≤ 0+40*i+450 := by
  have := state_time x i; unfold quietAt Track.P.emptyLog; scalar_time; omega
theorem outer_time (D n : ℕ) (x : Device) (i : ℕ) (r : ℝ) :
    (outer D).time (n,x,i,r) ≤ quiet.time (height D,x.2.2)+1000*(n+D+1) := by
  have := Save.P.addGain_time n x.2.1 i r
  unfold outer; scalar_time; rw [nat_time,height,Ruler.depth]; omega
end P
variable {B : Base} {k n N D v i : ℕ} {a : Scene} {p : Ladder} {x : Device}
theorem Valid.outer (hx : Valid B D n k N a p x v) (hi : i<2^n) (ho : i ∉ B.X) (r : ℝ) :
    Changed B D n k N a p v (a.shift n i r) p v 0 (Canopy.outer D n x i r)
      ((P.outer D).time (n,x,i,r)) := by
  have hz : Output B k n (height D) a p (a.shift n i r) p (expense n (height D)) 0
      (quiet (height D) x.2.2) (P.quiet.time (height D,x.2.2)) := by
    have ha := pack (p:=p) (q:=p) arg.fst P.quietAt (height D,x.2.2)
      rfl (by scalar_time; omega) (fun j _ => P.quietAt_time (height D) x.2.2 j)
      (fun j hj => (hx.levels j hj).outside hi ho r)
    rw [mul_zero] at ha; exact ha
  have ht := P.outer_time D n x i r
  have := hz.localCost
  simp only [Canopy.outer,hx.gains]
  exact ⟨⟨hx.tree,hz.valid,hx.marks,rfl⟩,hz.frame,by simp only [charge,assembleCost]; omega,
    by rw [mul_zero]; exact hz.childCost⟩
end
end WM.Canopy
