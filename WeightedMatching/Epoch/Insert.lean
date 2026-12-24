import WeightedMatching.Epoch.Patch
namespace WM.Epoch
open Stage Finset Machine Machine.Code
open Layer (Base SetE Arc L R)
open Track (Scene)
open Wiring (Log)
noncomputable section

variable {A σ : Type} {c : Plan} {B : Base} {a : Scene} {F : SetE} {e : Arc}
  {b : Delta.Prices} {m : Trie.Mask} {t u : ℕ} {x : Core σ}
  {s : Cable.Scene} {f : Fees} {R' : Stage.Inv σ}
  {P : Impl A σ} {i : A} {loss : ℝ}

def endpoints (B : Base) (a : Scene) (e : Arc) := marked B (marked B a (L e)) (R e)
def attach (D : ℕ) (P : Impl A σ) (a : Action σ Arc) :=
  let y := mark D P (a.1,L a.2)
  let z := mark D P ((a.1.1,y),R a.2)
  insertCopy P ((a.1.1,z),a.2)

namespace P
def attach (D : ℕ) (P : Impl A σ) : Code ℝ (Epoch.attach D P) :=
  let v := arg.fst.fst
  let y := (arg.fst.pair arg.snd.fst.snd.fst).seq (mark D P)
  let z := ((v.pair y).pair arg.snd.fst.snd.snd.fst).seq (mark D P)
  ((v.pair z).pair arg.snd).seq (insertCopy P)
theorem attach_time (D : ℕ) (P : Impl A σ) (v : Fixed) (x : Core σ) (l : Log) (e : Arc) :
    let y := Epoch.mark D P ((v,x,l),L e)
    let z := Epoch.mark D P ((v,y),R e)
    (attach D P).time ((v,x,l),e) ≤ (mark D P).time ((v,x,l),L e)+
      (mark D P).time ((v,y),R e)+(insertCopy P).time ((v,z),e)+100 := by
  unfold attach; scalar_time; unfold L R src dst; omega
end P

@[simp] theorem endpoints_H (B : Base) (a : Scene) (e : Arc) : (endpoints B a e).H=a.H := by
  simp [endpoints,marked_H]
@[simp] theorem endpoints_g (B : Base) (a : Scene) (e : Arc) : (endpoints B a e).g=a.g := by
  simp [endpoints,marked_g]
theorem endpoints_marked (B : Base) (a : Scene) (e : Arc) :
    (L e ∈ (endpoints B a e).Z ∨ L e ∉ B.X) ∧ (R e ∈ (endpoints B a e).Z ∨ R e ∉ B.X) :=
  ⟨(marked_self B a (L e)).imp_left (fun h => marked_Z _ (marked B a (L e)) (R e) h),marked_self ..⟩
theorem Space.endpoints (h : Space a F u) (B : Base) (e : Arc) :
    Space (Epoch.endpoints B a e) (insert e F) (u+1) := by
  have := h.marks; have := marked_card B a (L e)
  have := marked_card B (marked B a (L e)) (R e)
  exact ⟨by unfold Epoch.endpoints; omega,(card_insert_le ..).trans (Nat.succ_le_succ h.exceptions)⟩
theorem Ready.insertCopy (h : Ready c B a F) (he : e ∉ a.H ∪ F)
    (hb : c.allowed (insert e (a.H ∪ F))) (hu : Space a (insert e F) c.cap)
    (hz : (L e ∈ a.Z ∨ L e ∉ B.X) ∧ (R e ∈ a.Z ∨ R e ∉ B.X)) : Ready c B a (insert e F) := by
  refine ⟨by rw [union_insert]; exact hb,hu,
    disjoint_insert_right.mpr ⟨fun hm => he (mem_union_left _ hm),h.disjoint⟩,?_⟩
  intro f hf; rcases mem_insert.mp hf with rfl|hf
  · exact hz
  exact h.marked _ hf

theorem Active.insertCopy (h : Active c f R' B b a F s x t) (hc : c.Sound)
    (hs : Spec c.child f loss P i R') (m : Trie.Mask) (he : e ∉ a.H ∪ F)
    (hb : c.allowed (insert e (a.H ∪ F))) (hu : Space a (insert e F) c.cap)
    (hz : (L e ∈ a.Z ∨ L e ∉ B.X) ∧ (R e ∈ a.Z ∨ R e ∉ B.X)) (l : Log) :
    Done c.parent (Active c f R' B b a (insert e F)) s l
      (Epoch.insertCopy P ((c.fixed b m,x,l),e)) ((Epoch.P.insertCopy P).time ((c.fixed b m,x,l),e))
      (t+c.patchCost f+230) := by
  obtain ⟨p,v,g,w,h⟩ := h
  have hr := Atlas.Bounded.toRegular hb
  have ht := Wiring.copy_fine hc.room hr (mem_insert_self ..) c.d c.h
  have hw := Wiring.copied hr.keys he h.wires
  have hd := Delta.add (E:=F) (e:=e) (fun hh => he (mem_union_right _ hh))
  have hy := h.ready.insertCopy he hb hu hz
  apply (h.patch hc hs hy hd rfl ht hw l).weaken
  have := Epoch.P.insertCopy_time P (c.args b) m x l e
  simp only [Plan.fixed,Plan.args] at this ⊢; omega
end
end WM.Epoch
