import WeightedMatching.Epoch.Except
namespace WM.Epoch
open Stage Finset
open Layer (Base SetE Arc L R)
open Canopy (height Ladder Device)
open Track (Scene)
open Save (Gains)
open Wiring (Log applyLog)
noncomputable section

variable {A σ : Type} {c : Plan} {B : Base} {a : Scene} {p : Ladder} {F H : SetE}
  {b : Delta.Prices} {v w t : ℕ} {x : Core σ}
  {g : Gains} {s : Cable.Scene} {f : Fees} {R' : Stage.Inv σ}
  {P : Impl A σ} {i : A} {loss : ℝ}
def Plan.patchCost (c : Plan) (f : Fees) := f.edge+1400*(c.n+1)

theorem Live.patch (h : Live c f R' B b a F s x t p v g w) (hc : c.Sound)
    (hs : Spec c.child f loss P i R') (he : Ready c B a H)
    {e : Delta.Edits} (hd : Delta.Valid F H e) (ht : Delta.cost e=1)
    {u : Write} (hu : Wiring.Fine c.bits (Cable.width c.h) c.d [u])
    (hw : Cable.Wired (c.chart B a p) H (Delta.price c.n b) (Wiring.change u s c.d))
    (l : Log) :
    Done c.parent (Active c f R' B b a H) s l (Epoch.patch P ((c.args b,x,l),u,e))
      ((Epoch.P.patch P).time ((c.args b,x,l),u,e)) (t+c.patchCost f) := by
  let C := c.chart B a p
  let price := Delta.price c.n b
  let d := Delta.rename (Atlas.copy price) e
  have h₀ : Delta.Valid (C.children F price) (C.children H price) d :=
    (Delta.unchanged C.links).join (hd.rename (Atlas.Chart.copy_inj price))
      (Atlas.Chart.copy_disjoint ..) (Atlas.Chart.copy_disjoint ..)
  have h₁ := hs.above h.child (hu.above s)
  obtain ⟨l',w',ha,hb,hx,hc'⟩ := hs.replay h₁ h₀ (he.allowed h.valid b)
    (r:=[]) (by simp [Flow.legal]) (u::l)
  refine ⟨l'++[u],c.charge f B a p v+w',?_,Wiring.Safe.append (Plan.lower hb) (hc.safe hu),?_,?_⟩
  · rw [List.append_assoc]; exact ha
  · rw [Wiring.append]
    refine ⟨p,v,g,w',⟨he,h.valid,h.queue,?_,h.flow,hx,rfl⟩⟩
    rw [Plan.previous hb]; exact hw
  · have hk := Epoch.P.patch_time P (c.args b) x l u e ht
    rw [List.length_append,h.paid]
    simp only [d,price,Plan.args,Plan.patchCost,Fees.pay,Delta.cost_rename,ht,
      List.length_nil,List.length_cons,mul_zero,mul_one] at hk hc' ⊢
    omega

theorem Ready.drop (h : Ready c B a F) (e : Arc) : Ready c B a (F.erase e) := by
  exact ⟨Atlas.Bounded.sub h.bounds (union_subset_union Subset.rfl (erase_subset ..)),
    ⟨h.space.marks,(card_le_card (erase_subset ..)).trans h.space.exceptions⟩,
    Disjoint.mono_right (erase_subset ..) h.disjoint,fun _ he => h.marked _ (mem_of_mem_erase he)⟩

theorem Active.drop (h : Active c f R' B b a F s x t) (hc : c.Sound)
    (hs : Spec c.child f loss P i R') (m : Trie.Mask) {e : Arc} (he : e ∈ F) (l : Log) :
    Done c.parent (Active c f R' B b a (F.erase e)) s l
      (Epoch.drop P ((c.fixed b m,x,l),e)) ((Epoch.P.drop P).time ((c.fixed b m,x,l),e))
      (t+c.patchCost f+200) := by
  obtain ⟨p,v,g,w,h⟩ := h
  have hh : a.H ∪ F.erase e=(a.H ∪ F).erase e := by
    have hn := disjoint_left.mp h.ready.disjoint.symm he
    ext z; by_cases hz : z=e
    · simp [hz,hn]
    · simp [hz]
  have hu := mem_union_right a.H he
  have ht := Wiring.clear_fine hc.room h.ready.regular hu c.d (Cable.width c.h)
  have hw : Cable.Wired (c.chart B a p) (F.erase e) (Delta.price c.n b)
      (Wiring.change (Wiring.clear c.d e) s c.d) := by
    unfold Cable.Wired
    change Cable.Shows (a.H ∪ F.erase e) _ _
    rw [hh]; exact Wiring.cleared h.ready.regular.keys hu h.wires
  apply (h.patch hc hs (h.ready.drop e) (Delta.delete he) rfl ht hw l).weaken
  have := Epoch.P.drop_time P (c.args b) m x l e
  simp only [Plan.fixed,Plan.args] at this ⊢; omega

end
end WM.Epoch
