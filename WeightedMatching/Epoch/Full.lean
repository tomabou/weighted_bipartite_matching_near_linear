import WeightedMatching.Epoch.Table
namespace WM.Epoch
open Stage Finset
open Layer (Base SetE Arc)
open Track (Scene)
open Wiring (Log)
open Save (Gains)
noncomputable section

variable {A σ : Type} {c : Plan} {B : Base} {E : SetE} {e : Arc} {g : Gains}
  {b : Delta.Prices} {t u j : ℕ} {x : Table σ}
  {s z : Cable.Scene} {f : Fees} {R : Stage.Inv σ}
  {P : Impl A σ} {i : A} {loss : ℝ}
namespace full
variable (h : full c f R B b u E g s x t)
include h
theorem bound : c.allowed E := by
  obtain ⟨_,_,_,rfl,_,_,_,_,_,_,_,_,_,_,hy⟩ := h; exact hy.bound
theorem gains : x.2.1.1.2.1=g := by
  obtain ⟨_,_,_,_,rfl,_,_,_,_,_,_,_,_,_,hy⟩ := h; exact hy.gains
theorem above (hs : Spec c.child f loss P i R) (hz : Wiring.Above s z c.d) :
    full c f R B b u E g z x t := by
  obtain ⟨a,F,m,h₁,h₂,h₃,h₄,h₅,h₆,h₇,_,_,_,_,hy⟩ := h
  exact ⟨a,F,m,h₁,h₂,h₃,h₄,h₅,h₆,h₇,(hy.above hs hz).active⟩
theorem add (hc : c.Sound) (hs : Spec c.child f loss P i R) (ht : u<c.cap)
    (he : e ∉ E) (hb : c.allowed (insert e E)) (l : Log) :
    Done c.parent (full c f R B b (u+1) (insert e E) g) s l
      (Epoch.add c.D P ((x,l),e)) ((Epoch.P.add c.D P).time ((x,l),e)) (t+c.editCost f) := by
  obtain ⟨⟨w,r⟩,x⟩ := x
  unfold full at h; dsimp only at h
  obtain ⟨a,F,m,rfl,rfl,rfl,hm,hr,hl,hu,hx⟩ := h
  obtain ⟨l',t',ha,hb',hy,hh⟩ := hx.attach hc hs hm he hb hu ht l
  have hd := hr.add he (fun h => he (mem_union_left _ h)) (Atlas.Bounded.toRegular hb) false
  refine ⟨l',t',ha,hb',⟨endpoints B a e,insert e F,m,by rw [endpoints_H,union_insert],
    (endpoints_g ..).symm,rfl,hm,?_,?_,hu.endpoints B e,hy⟩,?_⟩
  · rw [endpoints_H]; exact hd
  · change (Layer.key e::r.1).length≤_; rw [List.length_cons]; omega
  · have hw := Epoch.P.add_time c.D P (c.fixed b m) r x l e
    have hf := c.fit f
    simp only [Plan.fixed,Plan.args] at hw hh ⊢; omega

theorem change (hc : c.Sound) (hs : Spec c.child f loss P i R) (hj : j<2^c.n) (d : ℝ) (l : Log) :
    Done c.parent (full c f R B b u E (Save.addGain c.n g j d)) s l
      (Epoch.change c.D P ((x,l),j,d)) ((Epoch.P.change c.D P).time ((x,l),j,d)) (t+c.gainCost f+100) := by
  obtain ⟨⟨w,r⟩,x⟩ := x
  unfold full at h; dsimp only at h
  obtain ⟨a,F,m,rfl,rfl,rfl,hm,hr,hl,hu,hx⟩ := h
  obtain ⟨l',t',ha,hb,hy,hh⟩ := hx.raise hc hs hm hj d l
  refine ⟨l',t',ha,hb,⟨a.shift c.n j d,F,m,rfl,rfl,rfl,hm,hr,hl,
    ⟨hu.marks,hu.exceptions⟩,hy⟩,?_⟩
  have := Epoch.P.change_time c.D P (c.fixed b m) r x l (j,d); omega

theorem remove (hc : c.Sound) (hs : Spec c.child f loss P i R) (he : e ∈ E) (l : Log) :
    Done c.parent (full c f R B b (u+1) (E.erase e) g) s l
      (Epoch.remove c.D P ((x,l),e)) ((Epoch.P.remove c.D P).time ((x,l),e)) (t+c.editCost f) := by
  obtain ⟨⟨w,r⟩,x⟩ := x
  unfold full at h; dsimp only at h
  obtain ⟨a,F,m,rfl,rfl,rfl,hm,hr,hl,hu,hx⟩ := h
  obtain ⟨p,v,g,w,hv⟩ := hx
  have hd := hr.remove he (Atlas.Bounded.toRegular hv.bound)
  have hw := Epoch.P.remove_time c.D P (c.fixed b m) r x l e
  have hf := c.fit f
  have hdj := hv.ready.disjoint
  have hb := hr.ordinary he
  have hl' : (Registry.remove c.n r e).1.length≤c.N+(u+1) := by change r.1.length≤_; omega
  simp only [Epoch.remove,trial,Plan.fixed,Plan.args] at hw ⊢
  by_cases hz : e ∈ a.H
  · rw [if_pos (hb.mpr hz)] at hw ⊢
    obtain ⟨l',t',ha,hb',hy,hh⟩ := hv.active.erase hc hs m hz l
    refine ⟨l',t',ha,hb',⟨a.erase e,F,m,(erase_eq hdj hz).symm,rfl,rfl,hm,hd,hl',
      ⟨hu.marks.trans (by omega),hu.exceptions.trans (by omega)⟩,hy⟩,?_⟩
    simp only [Plan.fixed,Plan.args] at hh
    have := c.localRate_ge; have := c.gain_ge f; unfold Plan.editCost; omega
  · rw [if_neg (mt hb.mp hz)] at hw ⊢
    have he' := (mem_union.mp he).resolve_left hz
    obtain ⟨l',t',ha,hb',hy,hh⟩ := hv.active.drop hc hs m he' l
    have heq : (a.H ∪ F).erase e=a.H ∪ F.erase e := by
      ext z; by_cases ha : z=e
      · simp [ha,hz]
      · simp [ha]
    rw [erase_eq_of_notMem hz] at hd
    refine ⟨l',t',ha,hb',⟨a,F.erase e,m,heq,rfl,rfl,hm,hd,hl',
      ⟨hu.marks.trans (by omega),(card_le_card (erase_subset ..)).trans (hu.exceptions.trans (by omega))⟩,hy⟩,?_⟩
    simp only [Plan.fixed,Plan.args] at hh
    unfold Plan.attachCost at hf; omega
end full
end
end WM.Epoch
