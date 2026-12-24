import WeightedMatching.Epoch.SetupTime
namespace WM.Epoch
open Stage Finset Machine Machine.Code
open Layer (Base SetE)
open Track (Scene)
open Wiring (Log applyLog Clean)
open Save (Gains)
noncomputable section

abbrev Params (A : Type) := (Calendar × ℕ) × A
abbrev Boot (A : Type) := Params A × Log × Gains × Parts
variable {A σ : Type}
def Plan.param (c : Plan) (i : A) : Params A := ((c.cal,c.d),i)
def second (P : Impl A σ) (i : A) (l : Log) (u : Draft) : Store (Table σ) :=
  let q := P.start.fn (i,u.2.1++l,u.2.2,[])
  (table u q.1,q.2)
def boot (D : ℕ) (P : Impl A σ) (a : Boot A) :=
  second P a.1.2 a.2.1 (setup D (a.1.1,a.2.2))

namespace P
def args : Code ℝ (fun a : (A × Log) × Draft =>
    (a.1.1,a.2.2.1++a.1.2,a.2.2.2,([] : Oracle.Arcs))) :=
  arg.fst.fst.pair ((arg.snd.snd.fst.append arg.fst.snd).pair (arg.snd.snd.snd.pair (atom .nil)))
def second (P : Impl A σ) : Code ℝ (fun a : (A × Log) × Draft => Epoch.second P a.1.1 a.1.2 a.2) :=
  (args.seq P.start.code).extend (
    let v := arg.fst.snd.fst
    (v.fst.pair (v.snd.pair arg.snd.fst)).pair arg.snd.snd)
def boot (D : ℕ) (P : Impl A σ) : Code ℝ (Epoch.boot D P) :=
  let v := (arg.fst.fst.pair arg.snd.snd).seq (setup D)
  ((arg.fst.snd.pair arg.snd.fst).pair v).seq (second P)

theorem args_time (i : A) (l : Log) (u : Draft) : args.time ((i,l),u)≤38*u.2.1.length+65 := by
  have := (arg (W:=ℝ) (Γ:=(A × Log) × Draft)).snd.snd.fst.append_le arg.fst.snd ((i,l),u)
  simp only [args,arg,fst,snd,time_pair,time_seq,time_atom,WM.Machine.Op.steps] at *; omega
theorem second_time (P : Impl A σ) (i : A) (l : Log) (u : Draft) :
    (second P).time ((i,l),u)≤P.start.code.time (i,u.2.1++l,u.2.2,[])+38*u.2.1.length+150 := by
  have := args_time i l u
  unfold second; scalar_time; omega
theorem boot_time (P : Impl A σ) (c : Plan) (i : A) (l : Log) (g : Gains) (z : Parts) :
    let u := c.out g z
    (boot c.D P).time (c.param i,l,g,z)≤(setup c.D).time (c.unit g z)+
      P.start.code.time (i,u.2.1++l,u.2.2,[])+38*u.2.1.length+200 := by
  have := second_time P i l (c.out g z)
  unfold boot; scalar_time
  simp only [Plan.param,Plan.out,Plan.unit] at *; omega
end P

variable {c : Plan} {E : SetE} {B : Base} {z : Parts}
  {s : Cable.Scene} {f : Fees} {R : Stage.Inv σ} {P : Impl A σ} {i : A} {loss : ℝ}

theorem boot_spec (h : Split c E B z) (hc : c.Sound) (hs : Spec c.child f loss P i R)
    (hl : Clean s c.d c.last) (l : Log) (g : Gains) :
    Done c.parent (full c f R B z.2.1.1 0 B.E g) s l (boot c.D P (c.param i,l,g,z))
      ((Epoch.P.boot c.D P).time (c.param i,l,g,z)) (c.bootCost f) := by
  let u := c.out g z
  have hw := h.fine hc g
  have hh : Clean (applyLog u.2.1 s) c.child.d c.child.last :=
    fun j hj ht => (hw.above s j hj).symm.trans (hl j (Nat.le_of_succ_le hj) ht)
  obtain ⟨r,w,hr,hf,hx,ht⟩ := hs.start (h.clean hc g) (z:=[]) ⟨by simp,rfl⟩ hh u.2.2 (u.2.1++l)
  obtain ⟨p,v,hy⟩ := h.opened hc g
  refine ⟨r++u.2.1,c.charge f B (Scene.initial B g) p v+w,?_,Wiring.Safe.append (Plan.lower hf)
    (hc.safe hw),?_,?_⟩
  · rw [List.append_assoc]; exact hr
  · rw [Wiring.append]
    exact formed (f:=f) h hc hy (hl _ le_rfl hc.depth) (Plan.previous hf _) hx
  · have hu := Epoch.P.boot_time P c i l g z
    have hd := initial_cost h f hy
    rw [List.length_append]; simp only [u] at hu ht ⊢; omega

end
end WM.Epoch
