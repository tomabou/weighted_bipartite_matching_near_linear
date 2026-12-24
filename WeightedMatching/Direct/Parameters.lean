import WeightedMatching.Repeat
import WeightedMatching.Scale.Bipartite

/-! Choose M by successive factors of 2^16, maintaining the value
as both an index and a field scalar. The operation count includes
the successful tests after the first sufficiently large M. -/
namespace WM.Direct
open Scale

abbrev Params (W : Type) := ℕ × ℕ × W
variable {W : Type} [Semiring W]

def init : Params W := (16,2^16,2^16)

def grow (n : ℕ) (s : Params W) : Params W :=
  if decide (n ≤ s.2.1) then s else (s.1+16,s.2.1*2^16,s.2.2*2^16)

def params (W : Type) [Semiring W] (n : ℕ) : Params W := (grow n)^[n] init

structure Sized (n : ℕ) (s : Params W) : Prop where
  level : 16 ≤ s.1
  multiple : 16 ∣ s.1
  size : s.2.1 = 2^s.1
  field : s.2.2 = (s.2.1:W)
  cap : s.2.1 ≤ 65536*(n+1)

variable {s : Params W} {n : ℕ}

theorem Sized.initial (n : ℕ) : Sized n (init (W := W)) := by
  refine ⟨le_rfl,dvd_refl _,rfl,?_,?_⟩
  · change (2:W)^16 = ((2^16:ℕ):W)
    push_cast
    norm_num
  · change 65536 ≤ 65536*(n+1)
    omega

theorem Sized.pos (h : Sized n s) : 0 < s.2.1 := by rw [h.size]; positivity

theorem Sized.grow_step (h : Sized n s) : Sized n (grow n s) := by
  unfold grow
  simp only [decide_eq_true_eq]
  split
  · exact h
  · rename_i ht
    refine ⟨by simp, dvd_add h.multiple (dvd_refl _),?_,?_,?_⟩
    · simp only [h.size,pow_add]
    · dsimp only
      rw [h.field]
      push_cast
      norm_num
    · change s.2.1 * 65536 ≤ _
      omega

theorem progress (n k : ℕ) :
    let s := (grow n)^[k] (init (W := W))
    Sized n s ∧ min k n ≤ s.2.1 := by
  induction k with
  | zero => exact ⟨Sized.initial n,by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h,hk⟩ := ih
    refine ⟨h.grow_step,?_⟩
    have hp := h.pos
    simp only [grow,decide_eq_true_eq]
    split <;> simp only [show (2:ℕ)^16 = 65536 by rfl] at * <;> omega

theorem params_spec (W : Type) [Semiring W] (n : ℕ) :
    Sized n (params W n) ∧ n ≤ (params W n).2.1 := by
  simpa only [min_self] using progress (W := W) n n

namespace P
open Machine Machine.Code
variable [Div W] [Sub W] [LinearOrder W]

def pow16I {Γ : Type} : Code W (fun _ : Γ => (2^16:ℕ)) :=
  (nat 2).seq (powI 16)

def pow16W {Γ : Type} : Code W (fun _ : Γ => (2^16:W)) :=
  ((constant 2).seq (powW 16)).castFun (by intros; simp)

def init {Γ : Type} : Code W (fun _ : Γ => (Direct.init : Params W)) :=
  (nat 16).pair (pow16I.pair pow16W)

def grow : Code W (fun x : ℕ × Params W => Direct.grow x.1 x.2) :=
  .branch (arg.fst.binary arg.snd.snd.fst .leI) arg.snd
    ((arg.snd.fst.binary (nat 16) .plusI).pair
      ((arg.snd.snd.fst.binary pow16I .mulI).pair (arg.snd.snd.snd.binary pow16W .times)))

def params : Code W (Direct.params W) := times arg init grow

macro "param_time" : tactic =>
  `(tactic| simp only [pow16I,pow16W,time_castFun,nat_time,constant_time,powI_time,powW_time,
    arg,fst,snd,binary,time_seq,time_atom,WM.Machine.Op.steps,time_pair,time_branch])

theorem init_time {Γ : Type} (x : Γ) : (init (W := W)).time x ≤ 220 := by
  unfold init
  param_time
  omega

set_option maxRecDepth 4000 in
theorem grow_time (n : ℕ) (p : Params W) : grow.time (n,p) ≤ 265 := by
  unfold grow
  param_time
  split <;> omega

theorem params_time (n : ℕ) : (params (W := W)).time n ≤ 272*n+230 := by
  have h := init_time (W := W) n
  apply le_trans (times_le _ _ _ _ 265 (grow_time n))
  scalar_time
  omega

end P
end WM.Direct
