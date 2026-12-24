import WeightedMatching.Repair.StackCode
namespace WM.Route.Repair
open Machine Machine.Code Cut
noncomputable section

abbrev View := Scene × Option Level × Stack
abbrev Step := Stack ⊕ Option (List ℕ)
def checkLevel (x : View) := x.2.2.head?.getD (emptyLevel x.1.2)
def need (i : ℕ) (x : View) :=
  decide (scale x.1 i ≤ margin (law x.1)*count (checkLevel x))
def applyFix (g i : ℕ) (x : View) : Answer :=
  x.2.1.elim (restart g x.1) fun a => renew x.1 a (scale x.1 i)
def act (g i : ℕ) (x : View) : Step :=
  (applyFix g i x).elim (fun a => .inl (repeatLevel i a)) (fun w => .inr (some w))
def nextView (x : View) : View := (x.1,some (checkLevel x),x.2.2.tail)
def liftStep (a : Level) (o : Step) : Step := o.elim (fun l => .inl (a::l)) Sum.inr
def below (f : View → Step) (x : View) := liftStep (checkLevel x) (f (nextView x))

def review (g : ℕ) : ℕ → View → Step
  | 0,x => if need 0 x then act g 0 x else .inr none
  | i+1,x => if need (i+1) x then act g (i+1) x else below (review g i) x

namespace P
def checkLevel : Code ℝ Repair.checkLevel :=
  (arg.snd.snd.unary .head?).binary (arg.fst.snd.seq emptyLevel) .getD
def need (i : ℕ) : Code ℝ (Repair.need i) :=
  (arg.fst.seq (scale i)).binary (((arg.fst.seq law).seq margin).binary checkLevel.snd.fst .mulI) .leI
def applyFix (g i : ℕ) : Code ℝ (Repair.applyFix g i) :=
  caseOpt arg.snd.fst (arg.fst.seq (restart g))
    ((arg.fst.fst.pair (arg.snd.pair (arg.fst.fst.seq (scale i)))).seq renew)
def act (g i : ℕ) : Code ℝ (Repair.act g i) :=
  caseSum (applyFix g i) (arg.snd.seq (repeatLevel i)).inl (arg.snd.unary .some).inr
def nextView : Code ℝ Repair.nextView :=
  arg.fst.pair ((checkLevel.unary .some).pair (arg.snd.snd.unary .tail))
def below {f : View → Step} (p : Code ℝ f) : Code ℝ (Repair.below f) :=
  caseSum (nextView.seq p) (((arg.fst.seq checkLevel).binary arg.snd .cons).inl) arg.snd.inr
def review (g : ℕ) : (i : ℕ) → Code ℝ (Repair.review g i)
  | 0 => branch (need 0) (act g 0) (atom .none).inr
  | i+1 => branch (need (i+1)) (act g (i+1)) (below (review g i))

theorem need_time (i : ℕ) (x : View) : (need i).time x ≤ 10*i+260 := by
  have := scale_time i x.1
  have := margin_time (Repair.law x.1)
  unfold need checkLevel emptyLevel Journal.P.empty law; scalar_time; unfold Repair.law at *; omega

theorem below_time {f : View → Step} (p : Code ℝ f) (x : View) :
    (below p).time x ≤ p.time (Repair.nextView x)+140 := by
  rw [below,time_caseSum,time_seq]
  cases f (Repair.nextView x) <;> simp only [Sum.elim_inl,Sum.elim_inr] <;>
    unfold nextView checkLevel emptyLevel Journal.P.empty <;> scalar_time <;> omega

theorem act_time (g i : ℕ) (x : View) :
    (act g i).time x ≤ (applyFix g i).time x+22*i+55 := by
  rw [act,time_caseSum]
  cases Repair.applyFix g i x with
  | inl a =>
    have := repeat_time i a
    simp only [Sum.elim_inl]; scalar_time; omega
  | inr w => simp only [Sum.elim_inr]; scalar_time; omega

theorem take_time {g i : ℕ} {x : View} (h : Repair.need i x) :
    Repair.review g i x = Repair.act g i x ∧
    (review g i).time x ≤ (act g i).time x+10*i+261 := by
  have ht := need_time i x
  cases i <;> rw [Repair.review,if_pos h,review,time_branch,if_pos h] <;> exact ⟨rfl,by omega⟩

theorem done_time {g : ℕ} {x : View} (h : Repair.need 0 x = false) :
    Repair.review g 0 x = .inr none ∧ (review g 0).time x ≤ 270 := by
  have ht := need_time 0 x
  rw [Repair.review,if_neg (by simp [h]),review,time_branch,if_neg (by simp [h])]
  exact ⟨rfl,by scalar_time; omega⟩

theorem skip_time {g i : ℕ} {x : View} (h : Repair.need (i+1) x = false) :
    Repair.review g (i+1) x = Repair.below (Repair.review g i) x ∧
    (review g (i+1)).time x ≤ (review g i).time (Repair.nextView x)+10*(i+1)+401 := by
  have := need_time (i+1) x
  have := below_time (review g i) x
  rw [Repair.review,if_neg (by simp [h]),review,time_branch,if_neg (by simp [h])]
  exact ⟨rfl,by omega⟩
end P

def rate (p : Rule) (g : ℕ) := topFee p g+fee p+1
def pool (p : Rule) (l : Stack) := 8*margin p*credit l
def idle (i : ℕ) := 600*(i+1)^2
def splitFee (p : Rule) (g d : ℕ) := 2*rate p g*penalty p d

def Parent (s : Scene) (V : Verts) (E : Edges) (m γ : Mass) (j i : ℕ) (u : Option Level) :=
  u.elim (j = 0) fun a => ∃ k, j = k+1 ∧ Good (law s) V E m γ k a ∧ Safe s a (i+1)

inductive Progress (p : Rule) (V : Verts) (E : Edges) (m γ : Mass) (g d j i : ℕ)
    (l : Stack) (t : ℕ) : Step → Prop
  | more {y : Stack} {δ : Mass}
      (ok : StackOK p V E m δ j y) (same : 0 < j → δ = γ)
      (length : y.length = l.length) (down : credit y < credit l)
      (time : t+rate p g*(pool p y+1) ≤ idle i+rate p g*pool p l) :
      Progress p V E m γ g d j i l t (.inl y)
  | stop (expanded : Expands V E m (quality p d)) (time : t ≤ idle i) :
      Progress p V E m γ g d j i l t (.inr none)
  | split {w : List ℕ} (found : Scan.Found V E m (ratio p) w)
      (time : t ≤ idle i+splitFee p g d*volume m w.toFinset) :
      Progress p V E m γ g d j i l t (.inr (some w))

end
end WM.Route.Repair
