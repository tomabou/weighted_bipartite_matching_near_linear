import WeightedMatching.Stage.Spec
namespace WM.Stage
open Machine Machine.Code Finset
open Layer (Arc SetE)
open Cable (Scene)
open Wiring (Log)
open Oracle (Arcs)
open Save (Gains)
noncomputable section

variable {A σ : Type} {p : Limits} {P : Impl A σ} {a : A} {f : Fees} {R : Inv σ} {loss : ℝ}
  {E F : SetE} {l : Arcs} {g : Gains} {s : Scene} {x : σ} {v : ℕ}

namespace Routine
variable (b : Routine (σ × A) σ)
def many : Routine (ℕ × σ × List A) σ :=
  ⟨fun x => x.2.2.foldl (fun y z => b.fn (y,z)) x.2.1,(arg.snd.seq b.code).traverse⟩

theorem many_nil (u : σ) : b.many.code.time (0,u,[])=12 := traverse_nil _ _ _
theorem many_cons (u : σ) (z : A) (l : List A) :
    b.many.code.time (0,u,z::l)=b.code.time (u,z)+b.many.code.time (0,b.fn (u,z),l)+20 := by
  unfold many; dsimp only; rw [traverse_cons]; scalar_time; omega
end Routine

theorem subtract (E : SetE) (e : Arc) (l : Arcs) :
    E \ (e::l).toFinset=E.erase e \ l.toFinset := by
  ext; simp [and_assoc]; tauto

theorem extend (E : SetE) (e : Arc) (l : Arcs) :
    E ∪ (e::l).toFinset=insert e E ∪ l.toFinset := by ext; simp

namespace Spec
variable (h : Spec p f loss P a R)
include h
theorem removeAll (hx : R E g s x v) (hn : l.Nodup) (he : l.toFinset ⊆ E) (u : Log) :
    Done p (R (E \ l.toFinset) g) s u (P.remove.many.fn (0,(x,u),l))
      (P.remove.many.code.time (0,(x,u),l)) (v+(f.edit+20)*l.length+12) := by
  induction l generalizing E s x v u with
  | nil =>
    rw [List.toFinset_nil,sdiff_empty,List.length_nil,mul_zero,add_zero,Routine.many_nil]
    exact Done.empty (x:=(x,u)) p hx 12
  | cons e l ih =>
    rw [List.nodup_cons] at hn
    rw [List.toFinset_cons,insert_subset_iff] at he
    have ht : l.toFinset ⊆ E.erase e := by
      intro z hz; exact mem_erase.mpr ⟨fun he' => hn.1 (List.mem_toFinset.mp (he' ▸ hz)),he.2 hz⟩
    rw [subtract,Routine.many_cons,List.length_cons,Nat.mul_succ]
    have hh := (h.remove hx he.1 u).thenDo (c:=(f.edit+20)*l.length+12)
      (fun s v hy => by rw [← Nat.add_assoc]; exact ih hy hn.2 ht _)
    exact hh.weaken (by simp only [Prod.mk.eta]; omega)

theorem addAll (hx : R E g s x v) (hn : l.Nodup) (he : Disjoint E l.toFinset)
    (hb : p.allowed (E ∪ l.toFinset)) (u : Log) :
    Done p (R (E ∪ l.toFinset) g) s u (P.add.many.fn (0,(x,u),l))
      (P.add.many.code.time (0,(x,u),l)) (v+(f.edit+20)*l.length+12) := by
  induction l generalizing E s x v u with
  | nil =>
    rw [List.toFinset_nil,union_empty,List.length_nil,mul_zero,add_zero,Routine.many_nil]
    exact Done.empty (x:=(x,u)) p hx 12
  | cons e l ih =>
    rw [List.nodup_cons] at hn
    rw [List.toFinset_cons,disjoint_insert_right] at he
    have ht : Disjoint (insert e E) l.toFinset :=
      disjoint_insert_left.mpr ⟨mt List.mem_toFinset.mp hn.1,he.2⟩
    rw [extend] at hb
    rw [extend,Routine.many_cons,List.length_cons,Nat.mul_succ]
    have hh := (h.add hx he.1 (Atlas.Bounded.sub hb subset_union_left) u).thenDo
      (c:=(f.edit+20)*l.length+12) (fun s v hy => by rw [← Nat.add_assoc]; exact ih hy hn.2 ht hb _)
    exact hh.weaken (by simp only [Prod.mk.eta]; omega)

theorem raiseAll {r : Flow.Changes} (hx : R E g s x v) (hr : Flow.legal p.n r) (u : Log) :
    Done p (R E (Flow.applyAll p.n g r)) s u (P.raise.many.fn (0,(x,u),r))
      (P.raise.many.code.time (0,(x,u),r)) (v+(f.gain+20)*r.length+12) := by
  induction r generalizing g s x v u with
  | nil =>
    rw [List.length_nil,mul_zero,add_zero,Routine.many_nil]
    exact Done.empty (x:=(x,u)) p hx 12
  | cons e r ih =>
    obtain ⟨i,z⟩ := e
    have ht : Flow.legal p.n r := fun a ha => hr a (List.mem_cons_of_mem _ ha)
    rw [Routine.many_cons,List.length_cons,Nat.mul_succ]
    have hh := (h.raise hx (hr _ List.mem_cons_self) z u).thenDo
      (c:=(f.gain+20)*r.length+12) (fun s v hy => by rw [← Nat.add_assoc]; exact ih hy ht _)
    exact hh.weaken (by simp only [Prod.mk.eta]; omega)
end Spec
end
end WM.Stage
