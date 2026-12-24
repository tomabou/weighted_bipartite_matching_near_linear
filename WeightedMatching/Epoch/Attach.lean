import WeightedMatching.Epoch.Insert
import WeightedMatching.Epoch.Raise
namespace WM.Epoch
open Stage Finset
open Layer (Base SetE Arc L R)
open Track (Scene)
open Wiring (Log)
noncomputable section
variable {A σ : Type} {c : Plan} {B : Base} {a : Scene} {F : SetE} {e : Arc}
  {b : Delta.Prices} {m : Trie.Mask} {t u : ℕ} {x : Core σ}
  {s : Cable.Scene} {f : Fees} {R' : Stage.Inv σ}
  {P : Impl A σ} {i : A} {loss : ℝ}

def Plan.attachCost (c : Plan) (f : Fees) := c.markCost f + c.markCost f + c.patchCost f+330
theorem Plan.fit (c : Plan) (f : Fees) :
    c.attachCost f+3000*(c.n+1)≤c.editCost f := by
  have := c.localRate_ge; have := c.gain_ge f
  unfold attachCost markCost patchCost editCost
  ring_nf; omega

theorem Active.attach (h : Active c f R' B b a F s x t) (hc : c.Sound)
    (hs : Spec c.child f loss P i R') (hm : Knows c B m) (he : e ∉ a.H ∪ F)
    (hb : c.allowed (insert e (a.H ∪ F))) (hu : Space a F u) (ht : u<c.cap) (l : Log) :
    Done c.parent (Active c f R' B b (endpoints B a e) (insert e F)) s l
      (Epoch.attach c.D P ((c.fixed b m,x,l),e))
      ((Epoch.P.attach c.D P).time ((c.fixed b m,x,l),e)) (t+c.attachCost f) := by
  have ha := (Atlas.Bounded.toRegular hb).data _ (mem_insert_self ..)
  have := hu.marks
  have h₁ := h.mark hc hs hm ha.left (by omega) l
  have h₂ := h₁.thenDo (c:=c.markCost f) (fun s v hy =>
    hy.mark hc hs hm ha.right (by have := marked_card B a (L e); omega) _)
  have h₃ : e ∉ (endpoints B a e).H ∪ F := by rwa [endpoints_H]
  have h₄ : c.allowed (insert e ((endpoints B a e).H ∪ F)) := by rwa [endpoints_H]
  have hh := h₂.thenDo (c:=c.patchCost f+230) (fun s v hy => by
    rw [← Nat.add_assoc]
    exact hy.insertCopy hc hs m h₃ h₄ ((hu.endpoints B e).mono ht) (endpoints_marked B a e) _)
  apply hh.weaken
  have hw := Epoch.P.attach_time c.D P (c.fixed b m) x l e
  simp only [Plan.attachCost,Prod.mk.eta] at hw ⊢; omega
end
end WM.Epoch
