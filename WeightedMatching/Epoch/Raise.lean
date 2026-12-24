import WeightedMatching.Epoch.Actions
namespace WM.Epoch
open Stage Machine Machine.Code Finset
open Layer (Base SetE Arc)
open Canopy (height Ladder Device)
open Track (Scene)
open Flow (Changes)
open Save (Gains)
open Wiring (Log Above applyLog)
noncomputable section

variable {A σ : Type} {c : Plan} {B : Base} {a : Scene} {p : Ladder} {F : SetE}
  {b : Delta.Prices} {m : Trie.Mask} {v w t j : ℕ} {x : Core σ} {y : Device}
  {g : Gains} {s : Cable.Scene} {f : Fees} {R : Stage.Inv σ}
  {P : Impl A σ} {i : A} {loss : ℝ}

theorem choose_time (D n : ℕ) (m : Trie.Mask) (y : Device) (j : ℕ) (r : ℝ) :
    (Epoch.P.choose D).time ((n,m),y,j,r) ≤
      (if Trie.member n m j then (Canopy.P.raise D).time (n,y,j,r)
        else (Canopy.P.outer D).time (n,y,j,r))+500*(n+height D+1) := by
  have := Trie.P.member_time n m j; have := Atlas.P.root_time (height D) n
  unfold Epoch.P.choose
  rw [time_branch]
  by_cases h : Trie.member n m j
  · simp only [if_pos h]; scalar_time; rw [nat_time]; omega
  · simp only [if_neg h]; scalar_time; omega

theorem choose_spec (h : Canopy.Valid B c.D c.n c.k c.N a p y v) (hm : Knows c B m)
    (hj : j<2^c.n) (r : ℝ) :
    let U : Raise := ((c.n,m),y,j,r)
    let z := choose c.D U
    z.2=[(if j ∈ B.X then Atlas.root c.h c.n else j,r)] ∧
    ∃ time, Canopy.Changed B c.D c.n c.k c.N a p v (a.shift c.n j r) p v 0 z.1 time ∧
      (Epoch.P.choose c.D).time U≤time+500*(c.n+c.h+1) := by
  have ht := choose_time c.D c.n m y j r
  simp only [choose,Plan.h]
  by_cases h₀ : j ∈ B.X
  · have hh := (hm _ hj).mpr h₀
    rw [if_pos h₀,if_pos hh]
    rw [if_pos hh] at ht
    exact ⟨rfl,_,h.raise h₀ r,ht⟩
  · have hh := mt (hm _ hj).mp h₀
    rw [if_neg h₀,if_neg hh]
    rw [if_neg hh] at ht
    exact ⟨rfl,_,h.outer hj h₀ r,ht⟩

theorem Active.raise (h : Active c f R B b a F s x t) (hc : c.Sound) (hs : Spec c.child f loss P i R)
    (hm : Knows c B m) (hj : j<2^c.n) (r : ℝ) (l : Log) :
    Done c.parent (Active c f R B b (a.shift c.n j r) F) s l
      (Epoch.raise c.D P ((c.fixed b m,x,l),j,r))
      ((Epoch.P.raise c.D P).time ((c.fixed b m,x,l),j,r)) (t+c.gainCost f) := by
  obtain ⟨p,v,g,w,h⟩ := h
  let U : Raise := ((c.n,m),x.1.1,j,r)
  let z := choose c.D U
  obtain ⟨he,time,hy,ht⟩ := choose_spec h.valid hm hj r
  have hl : z.2.length≤1 := by rw [show z.2=_ from he]; exact le_rfl
  have hb : Flow.Baseline (c.chart B a p) (c.chart B (a.shift c.n j r) p) z.2 := by
    rw [show z.2=_ from he]
    exact Flow.raised (Node.revised h.valid hy) rfl h.valid.limits.vertices rfl hj
  have hu := h.work hc hs hy hl hb Subset.rfl (h.ready.raise j r)
    (z:=s) h.wires (fun _ _ => rfl) l
  apply hu.weaken
  have hw := Epoch.P.raise_time c.D P (c.args b) m x l j r
  have := c.localRate_ge
  simp only [Plan.fixed,Plan.args,Plan.stepCost,Plan.gainCost,Plan.h,z,U,Nat.mul_zero,Prod.mk.eta] at ht hw this ⊢
  omega

theorem erase_eq {e : Arc} (hd : Disjoint a.H F) (he : e ∈ a.H) :
    (a.erase e).H ∪ F=(a.H ∪ F).erase e := by
  have hm := disjoint_left.mp hd he
  ext z; by_cases hz : z=e
  · simp [Scene.erase,hz,hm]
  · simp [Scene.erase,hz]
theorem Active.erase (h : Active c f R B b a F s x t) (hc : c.Sound) (hs : Spec c.child f loss P i R)
    (m : Trie.Mask) {e : Arc} (he : e ∈ a.H) (l : Log) :
    Done c.parent (Active c f R B b (a.erase e) F) s l
      (Epoch.erase c.D P ((c.fixed b m,x,l),e))
      ((Epoch.P.erase c.D P).time ((c.fixed b m,x,l),e)) (t+c.gainCost f) := by
  obtain ⟨p,v,g,w,h⟩ := h
  obtain ⟨q,j,hy⟩ := h.valid.remove he
  have hb := Flow.unchanged (Node.revised h.valid hy) rfl rfl
  have ht := mem_union_left F he
  have hz := Wiring.clear_fine hc.room h.ready.regular ht c.d (Cable.width c.h)
  have ho : Cable.Shows ((a.erase e).H ∪ F) (Cable.edge (c.chart B a p) (Delta.price c.n b))
      (applyLog [Wiring.clear c.d e] s c.d) := by
    rw [erase_eq h.ready.disjoint he]
    exact Wiring.cleared h.ready.regular.keys ht h.wires
  have hu := h.work hc hs hy (by simp) hb (erase_subset ..) (h.ready.erase e) ho
    (hz.above s) ([Wiring.clear c.d e]++l)
  apply hu.prepend (hc.safe hz)
  have hw := Epoch.P.erase_time c.D P (c.args b) m x l e
  have := c.rate_large
  simp only [Plan.fixed,Plan.args,Plan.stepCost,Plan.gainCost,Nat.mul_zero,
    List.length_cons,List.length_nil,List.cons_append,List.nil_append] at hw ⊢
  omega
end
end WM.Epoch
