import WeightedMatching.Epoch.Actions
namespace WM.Epoch
open Stage Machine Machine.Code Finset
open Layer (Base SetE Arc L R)
open Canopy (height Ladder Device)
open Track (Scene)
open Save (Gains)
open Wiring (Log)
noncomputable section
variable {A σ : Type} {c : Plan} {B : Base} {a : Scene} {p : Ladder} {F : SetE}
  {b : Delta.Prices} {m : Trie.Mask} {v t j u : ℕ} {x : Core σ}
  {s : Cable.Scene} {f : Fees} {R' : Stage.Inv σ}
  {P : Impl A σ} {i : A} {loss : ℝ}

def Plan.markCost (c : Plan) (f : Fees) := c.gainCost f+Plan.smallRate f*Canopy.capacity c.D c.n c.k
theorem marked_H (B : Base) (a : Scene) (j : ℕ) : (marked B a j).H=a.H := by
  unfold marked; split <;> rfl
theorem marked_g (B : Base) (a : Scene) (j : ℕ) : (marked B a j).g=a.g := by
  unfold marked; split <;> rfl
theorem marked_Z (B : Base) (a : Scene) (j : ℕ) : a.Z ⊆ (marked B a j).Z := by
  unfold marked; split
  · exact subset_insert ..
  · exact Subset.rfl
theorem marked_card (B : Base) (a : Scene) (j : ℕ) : (marked B a j).Z.card ≤ a.Z.card+1 := by
  unfold marked; split
  · exact card_insert_le ..
  · omega
theorem marked_self (B : Base) (a : Scene) (j : ℕ) : j ∈ (marked B a j).Z ∨ j ∉ B.X := by
  by_cases h : j ∈ B.X
  · left; by_cases hh : j ∈ a.Z
    · exact marked_Z _ _ _ hh
    · simp [marked,h,hh,Scene.mark]
  · exact .inr h

theorem Live.need_iff {g w} (h : Live c f R' B b a F s x t p v g w)
    (hm : Knows c B m) (hj : j<2^c.n) :
    need c.n m x.1.1 j ↔ j ∈ B.X ∧ j ∉ a.Z := by
  simp only [need,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,hm _ hj]
  exact and_congr_right fun hj => not_congr (h.valid.marks _ hj)

theorem Active.mark (h : Active c f R' B b a F s x t) (hc : c.Sound) (hs : Spec c.child f loss P i R')
    (hm : Knows c B m) (hj : j<2^c.n) (hu : a.Z.card+1≤2*c.cap) (l : Log) :
    Done c.parent (Active c f R' B b (marked B a j) F) s l
      (Epoch.mark c.D P ((c.fixed b m,x,l),j))
      ((Epoch.P.mark c.D P).time ((c.fixed b m,x,l),j)) (t+c.markCost f) := by
  obtain ⟨p,v,g,w,h⟩ := h
  have ht := Epoch.P.mark_time c.D P (c.args b) m x l j
  have hh := c.localRate_ge
  simp only [Epoch.mark,Plan.fixed,Plan.args,marked] at ht ⊢
  by_cases h₀ : j ∈ B.X ∧ j ∉ a.Z
  · have hn := (h.need_iff hm hj).mpr h₀
    rw [if_pos hn] at ht
    rw [if_pos hn,if_pos h₀]
    obtain ⟨q,hy⟩ := h.valid.light h₀.1 h₀.2
    have hb := Flow.unchanged (Node.revised h.valid hy) rfl rfl
    have he := h.ready.mark (i:=j) ⟨(card_insert_le ..).trans hu,h.ready.space.exceptions⟩
    have hw := h.work hc hs hy (by simp) hb Subset.rfl he (z:=s) h.wires (fun _ _ => rfl) l
    apply hw.weaken
    simp only [Plan.args,Plan.stepCost,Plan.markCost,Plan.gainCost,Nat.mul_one]
    omega
  · have hn := mt (h.need_iff hm hj).mp h₀
    rw [if_neg hn] at ht
    rw [if_neg hn,if_neg h₀]
    refine ⟨[],t,rfl,Wiring.Safe.empty _ _ _ _,h.active,?_⟩
    simp only [Plan.markCost,Plan.gainCost,List.length_nil]
    omega
end
end WM.Epoch
