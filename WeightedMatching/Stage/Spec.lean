import WeightedMatching.Wiring.Programs
import WeightedMatching.Canopy.Outside

/-! Each recursive stage has actual code for six operations.  A state carries
no mathematical sets, functions, or potential.  The ghosted diagram is rebuilt
by applying just the new prefix of the write list, with no scan of its tail. -/
namespace WM.Stage
open Machine
open Layer (Arc SetE)
open Cable (Scene Output Delivers)
open Wiring (Log Safe Clean Above applyLog)
open Oracle (Arcs Lists Asked Reply)
open Save (Gains)
noncomputable section

structure Limits where
  n : ℕ
  k : ℕ
  m : ℕ
  mass : ℝ
  bits : ℕ
  ports : ℕ
  d : ℕ
  last : ℕ

def Limits.allowed (p : Limits) := Atlas.Bounded p.n p.k p.m p.mass
def Limits.safe (p : Limits) := Safe p.bits p.ports p.d p.last

structure Fees where
  startup : ℕ
  wipe : ℕ
  edit : ℕ
  gain : ℕ
  ask : ℕ

structure Routine (A B : Type) where
  fn : A → B
  code : Code ℝ fn
abbrev Store (σ : Type) := σ × Log
abbrev Init (A : Type) := A × Log × Gains × Arcs
abbrev Change := ℕ × ℝ

structure Impl (A σ : Type) where
  start : Routine (Init A) (Store σ)
  wipe : Routine (Store σ) Log
  remove : Routine (Store σ × Arc) (Store σ)
  add : Routine (Store σ × Arc) (Store σ)
  raise : Routine (Store σ × Change) (Store σ)
  ask : Routine σ Output

abbrev Post (σ : Type) := Scene → σ → ℕ → Prop
abbrev Inv (σ : Type) := SetE → Gains → Post σ

def Done {σ : Type} (p : Limits) (H : Post σ) (s : Scene) (l : Log) (x : Store σ)
    (time budget : ℕ) : Prop :=
  ∃ (u : Log) (v : ℕ), x.2=u++l ∧ p.safe u ∧ H (applyLog u s) x.1 v ∧ time+u.length+v≤budget

def Wiped (p : Limits) (s : Scene) (l r : Log) (time budget : ℕ) : Prop :=
  ∃ u, r=u++l ∧ p.safe u ∧ Clean (applyLog u s) p.d p.last ∧ time+u.length≤budget

structure Answer (p : Limits) (E : SetE) (g : Gains) (s : Scene) (a : ℝ)
    (y : Output) (time budget : ℕ) : Prop where
  reply : ∃ q, Reply E p.n g a q y.1 ∧ Delivers p.ports p.bits p.d p.last s E q y
  spent : time+Cable.length y≤budget

structure Spec {A σ : Type} (p : Limits) (f : Fees) (loss : ℝ)
    (P : Impl A σ) (a : A) (R : Inv σ) : Prop where
  nonneg : 0 ≤ loss
  bound : ∀ {E g s x v}, R E g s x v → p.allowed E
  above : ∀ {E g s t x v}, R E g s x v → Above s t p.d → R E g t x v
  start : ∀ {E z s}, p.allowed E → Lists E z → Clean s p.d p.last → ∀ g l,
    Done p (R E g) s l (P.start.fn (a,l,g,z)) (P.start.code.time (a,l,g,z)) f.startup
  wipe : ∀ {E g s x v}, R E g s x v → ∀ l,
    Wiped p s l (P.wipe.fn (x,l)) (P.wipe.code.time (x,l)) f.wipe
  remove : ∀ {E g s x v e}, R E g s x v → e ∈ E → ∀ l,
    Done p (R (E.erase e) g) s l (P.remove.fn ((x,l),e)) (P.remove.code.time ((x,l),e)) (v+f.edit)
  add : ∀ {E g s x v e}, R E g s x v → e ∉ E → p.allowed (insert e E) → ∀ l,
    Done p (R (insert e E) g) s l (P.add.fn ((x,l),e)) (P.add.code.time ((x,l),e)) (v+f.edit)
  raise : ∀ {E g s x v i}, R E g s x v → i<2^p.n → ∀ r l,
    Done p (R E (Save.addGain p.n g i r)) s l (P.raise.fn ((x,l),i,r))
      (P.raise.code.time ((x,l),i,r)) (v+f.gain)
  ask : ∀ {E g s x v}, R E g s x v → Asked E p.n g →
    Answer p E g s loss (P.ask.fn x) (P.ask.code.time x) f.ask

variable {σ : Type} {p : Limits} {s : Scene} {l r : Log} {x : Store σ} {t b c k : ℕ}
  {H K : Post σ}
theorem Done.empty (p : Limits) (h : H s x.1 b) (t : ℕ) :
    Done p H s x.2 x t (b+t) :=
  ⟨[],b,rfl,Safe.empty _ _ _ _,h,by simp [Nat.add_comm]⟩
theorem Done.weaken (h : Done p H s l x t b) (ht : k+b ≤ t+c) : Done p H s l x k c := by
  obtain ⟨u,v,he,ha,hx,hh⟩ := h
  exact ⟨u,v,he,ha,hx,by omega⟩
theorem Done.prepend (h : Done p H (applyLog r s) (r++l) x t b) (hr : p.safe r)
    (hb : k+r.length+b ≤ t+c) : Done p H s l x k c := by
  obtain ⟨u,v,he,ha,hx,ht⟩ := h
  exact ⟨u++r,v,by rw [he,List.append_assoc],Safe.append ha hr,
    by rw [Wiring.append]; exact hx,by rw [List.length_append]; omega⟩
theorem Done.thenDo {τ : Type} {J : Post τ} {y : Store τ}
    (h : Done p H s l x t b)
    (hn : ∀ s v, H s x.1 v → Done p J s x.2 y k (v+c)) :
    Done p J s l y (t+k) (b+c) := by
  obtain ⟨u,v,he,ha,hx,ht⟩ := h
  have hh := hn _ _ hx
  rw [he] at hh
  exact hh.prepend ha (by omega)

end
end WM.Stage
