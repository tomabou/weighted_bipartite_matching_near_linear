import WeightedMatching.Roll.Reset
namespace WM.Roll
open Stage Epoch Finset Machine Machine.Code
open Layer (Base SetE Arc)
open Wiring (Log Clean applyLog)
open Save (Gains)
noncomputable section
variable {A σ : Type}

abbrev Op (σ : Type) := Routine (Epoch.Edit σ) (Store (Epoch.Table σ))
def removing (D : ℕ) (P : Impl A σ) : Op σ :=
  ⟨Epoch.remove D P,Epoch.P.remove D P⟩
def step (Q : Op σ) (a : Store (State A σ) × Arc) :=
  combine (next a.1.1.1) (Q.fn ((a.1.1.2,a.1.2),a.2))
def edit (D : ℕ) (P : Impl A σ) (Q : Op σ) (a : Store (State A σ) × Arc) :=
  step Q (reset D P a.1,a.2)
def raise (D : ℕ) (P : Impl A σ) (a : Store (State A σ) × Change) :=
  combine a.1.1.1 (Epoch.change D P ((a.1.1.2,a.1.2),a.2))

namespace P
def step (Q : Op σ) : Code ℝ (@Roll.step A σ Q) :=
  let x := (arg.fst.fst.snd.pair arg.fst.snd).pair arg.snd
  ((arg.fst.fst.fst.seq next).pair (x.seq Q.code)).seq combine
def edit (D : ℕ) (P : Impl A σ) (Q : Op σ) : Code ℝ (Roll.edit D P Q) :=
  ((arg.fst.seq (reset D P)).pair arg.snd).seq (step Q)
def raise (D : ℕ) (P : Impl A σ) : Code ℝ (Roll.raise D P) :=
  let x := (arg.fst.fst.snd.pair arg.fst.snd).pair arg.snd
  (arg.fst.fst.fst.pair (x.seq (Epoch.P.change D P))).seq combine

theorem step_time (Q : Op σ) (x : State A σ) (l : Log) (e : Arc) :
    (step Q).time ((x,l),e) ≤ Q.code.time ((x.2,l),e)+120 := by
  unfold step combine next; scalar_time; omega
theorem edit_time (D : ℕ) (P : Impl A σ) (Q : Op σ) (x : State A σ) (l : Log) (e : Arc) :
    (edit D P Q).time ((x,l),e) ≤ (reset D P).time (x,l)+
      (step Q).time (Roll.reset D P (x,l),e)+30 := by
  unfold edit; scalar_time; omega
theorem raise_time (D : ℕ) (P : Impl A σ) (x : State A σ) (l : Log) (j : Change) :
    (raise D P).time ((x,l),j) ≤ (Epoch.P.change D P).time ((x.2,l),j)+100 := by
  unfold raise combine; scalar_time; omega
end P

variable {c : Plan} {E F U : SetE} {e : Arc} {g : Gains} {x : State A σ} {s : Cable.Scene}
  {v j : ℕ} {f : Fees} {i : A} {P : Impl A σ} {R : Stage.Inv σ} {loss : ℝ}

theorem lost {u : ℕ} (h : (U \ E).card≤u) (hf : E.erase e ⊆ F) :
    (U \ F).card≤u+1 := by
  have hs : U \ F ⊆ insert e (U \ E) := by
    intro y hy; obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    by_cases he : y=e
    · exact mem_insert.mpr (.inl he)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨hy,fun hh => hn (hf (mem_erase.mpr ⟨he,hh⟩))⟩)
  exact (card_le_card hs).trans ((card_insert_le ..).trans (Nat.succ_le_succ h))

def Updates (c : Plan) (f : Fees) (R : Stage.Inv σ) (Q : Op σ) (E F : SetE) (e : Arc) :=
  ∀ {B b u g s x v}, full c f R B b u E g s x v → u<c.cap → ∀ l,
    Done c.parent (full c f R B b (u+1) F g) s l (Q.fn ((x,l),e)) (Q.code.time ((x,l),e))
      (v+c.editCost f)

theorem young.step (h : young c f i R E g s x v) {Q : Op σ}
    (hf : E.erase e ⊆ F) (hq : Updates c f R Q E F e) (l : Log) :
    Done c.parent (valid c f i R F g) s l (Roll.step Q ((x,l),e))
      ((Roll.P.step Q).time ((x,l),e)) (v+(c.editCost f+c.resetCost f+120)) := by
  obtain ⟨⟨E₀,B,b,t,hp,_,hl,hr,ht,he⟩,hj⟩ := h
  obtain ⟨u,w,h₁,h₂,h₃,h₄⟩ := hq ht (by unfold Plan.cap; omega) l
  refine ⟨u,w+(x.1.2.2+1)*c.resetCost f,h₁,h₂,⟨E₀,B,b,w,hp,hj,lost hl hf,hr,?_,rfl⟩,?_⟩
  · rw [Nat.add_assoc] at h₃; exact h₃
  · have := Roll.P.step_time Q x l e
    rw [Nat.succ_mul]; omega

theorem valid.edit (h : valid c f i R E g s x v) (hc : c.Sound) (hs : Spec c.child f loss P i R)
    {Q : Op σ} (hf : E.erase e ⊆ F) (hq : Updates c f R Q E F e) (l : Log) :
    Done c.parent (valid c f i R F g) s l (Roll.edit c.D P Q ((x,l),e))
      ((Roll.P.edit c.D P Q).time ((x,l),e)) (v+(c.fees f).edit) := by
  have hu := (h.reset hc hs l).thenDo (c:=c.editCost f+c.resetCost f+120)
    (fun _ _ hx => hx.step hf hq _)
  apply hu.weaken
  have := Roll.P.edit_time c.D P Q x l e
  simp only [Prod.mk.eta,Plan.fees]; omega

theorem valid.raise (h : valid c f i R E g s x v) (hc : c.Sound) (hs : Spec c.child f loss P i R)
    (hj : j<2^c.n) (r : ℝ) (l : Log) :
    Done c.parent (valid c f i R E (Save.addGain c.n g j r)) s l (Roll.raise c.D P ((x,l),j,r))
      ((Roll.P.raise c.D P).time ((x,l),j,r)) (v+(c.fees f).gain) := by
  obtain ⟨E₀,B,b,t,hp,hu,hl,hr,ht,he⟩ := h
  obtain ⟨u,w,h₁,h₂,h₃,h₄⟩ := ht.change hc hs hj r l
  refine ⟨u,w+x.1.2.2*c.resetCost f,h₁,h₂,⟨E₀,B,b,w,hp,hu,hl,hr,h₃,rfl⟩,?_⟩
  have := Roll.P.raise_time c.D P x l (j,r)
  simp only [Plan.fees]; omega
end
end WM.Roll
