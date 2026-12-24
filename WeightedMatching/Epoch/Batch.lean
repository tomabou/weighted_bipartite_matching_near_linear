import WeightedMatching.Epoch.Full
namespace WM.Epoch
open Stage Finset
open Layer (Base SetE Arc)
open Oracle (Arcs)
open Wiring (Log)
open Save (Gains)
noncomputable section

variable {A σ : Type} {c : Plan} {B : Base} {E : SetE} {g : Gains}
  {b : Delta.Prices} {t u j : ℕ} {x : Table σ}
  {s : Cable.Scene} {f : Fees} {R : Stage.Inv σ} {l : Arcs}
  {P : Impl A σ} {i : A} {loss : ℝ}

theorem full.mono (h : full c f R B b u E g s x t) (hj : u≤j) : full c f R B b j E g s x t := by
  obtain ⟨a,F,m,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hx⟩ := h
  exact ⟨a,F,m,h₁,h₂,h₃,h₄,h₅,by omega,h₇.mono hj,hx⟩

theorem full.many (h : full c f R B b u E g s x t) (hc : c.Sound) (hs : Spec c.child f loss P i R)
    (ht : u+l.length≤c.cap) (hl : l.Nodup) (hd : Disjoint E l.toFinset)
    (hb : c.allowed (E ∪ l.toFinset)) (r : Log) :
    Done c.parent (full c f R B b (u+l.length) (E ∪ l.toFinset) g) s r
      ((adding c.D P).many.fn (0,(x,r),l)) ((adding c.D P).many.code.time (0,(x,r),l))
      (t+(c.editCost f+20)*l.length+12) := by
  induction l generalizing E u s t x r with
  | nil =>
    rw [List.length_nil,Nat.add_zero,List.toFinset_nil,union_empty,Routine.many_nil,mul_zero,add_zero]
    exact Done.empty (x:=(x,r)) c.parent h 12
  | cons e l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons,disjoint_insert_right] at hd
    rw [List.length_cons] at ht
    have hd' : Disjoint (insert e E) l.toFinset := disjoint_insert_left.mpr ⟨mt List.mem_toFinset.mp hl.1,hd.2⟩
    rw [Stage.extend] at hb
    have h₁ := h.add hc hs (by omega) hd.1 (Atlas.Bounded.sub hb subset_union_left) r
    have h₂ := h₁.thenDo (c:=(c.editCost f+20)*l.length+12) (fun s v hy => by
      rw [← Nat.add_assoc]; exact ih hy (by omega) hl.2 hd' hb _)
    rw [Stage.extend,List.length_cons,show u+(l.length+1)=u+1+l.length by omega,
      Routine.many_cons,Nat.mul_succ]
    apply h₂.weaken
    simp only [adding,Prod.mk.eta]; omega
end
end WM.Epoch
