import WeightedMatching.Tower.Stack

namespace WM.Tower.P
open Layer Route.Refine Finset Machine Machine.Code
noncomputable section

def beside : Code ℝ (fun a : Step × Output => Tower.beside a.1 a.2) :=
  (arg.fst.fst.binary arg.snd.fst .cons).pair (arg.fst.snd.binary arg.snd.snd .cons)
def blank : Code ℝ (fun _ : List State => Tower.blank) :=
  ((atom .empty).pair (atom .empty)).pair ((atom .zeroI).pair ((atom .empty).pair (atom .empty)))
def next : Code ℝ Tower.next :=
  let a := arg.fst.snd
  let t := a.snd.snd.binary (arg.fst.fst.snd.seq toWeight) (.quotient (div_zero (G₀ := ℝ)))
  (arg.fst.fst.pair (a.fst.pair (a.snd.fst.pair t))).pair arg.snd
def upper : Code ℝ (fun u : Opening × Step => Tower.upper u.1 u.2) :=
  ((arg.fst.fst.fst.seq next).pair ((atom .zeroI).pair arg.fst.fst.snd.snd)).pair arg.snd.snd
def step : Code ℝ Tower.step :=
  let t := arg.fst.snd
  (arg.fst.fst.pair ((t.unary .head?).binary (t.seq blank) .getD)).pair arg.snd
def higher : Code ℝ (fun u : Task × Step => Tower.higher u.1 u.2) :=
  ((arg.fst.fst.fst.seq next).pair (arg.fst.fst.snd.unary .tail)).pair
    (arg.fst.snd.fst.pair arg.snd.snd)
def beginAll (g d : ℕ) : (h : ℕ) → Code ℝ (Tower.beginAll g d h)
  | 0 => (atom .nil).pair (atom .nil)
  | h+1 => (Layer.P.launch g d).extend (arg.snd.pair (upper.seq (beginAll g d h)) |>.seq beside)
def deleteAll (g d : ℕ) : (h : ℕ) → Code ℝ (Tower.deleteAll g d h)
  | 0 => (atom .nil).pair (atom .nil)
  | h+1 => (step.seq (Layer.P.update g d)).extend
    (arg.snd.pair (higher.seq (deleteAll g d h)) |>.seq beside)

theorem next_time (u : Environment) : next.time u ≤ 14*u.1.1.2+90 := by
  have := toWeight_time (W:=ℝ) u.1.1.2
  unfold next; scalar_time; omega
theorem upper_time (a : Opening) (y : Step) : upper.time (a,y) ≤ 14*a.1.1.1.1.2+125 := by
  have := next_time a.1.1; unfold upper; scalar_time; omega
theorem higher_time (a : Task) (y : Step) : higher.time (a,y) ≤ 14*a.1.1.1.1.2+135 := by
  have := next_time a.1.1; unfold higher; scalar_time; omega
theorem begin_time (g d h : ℕ) (a : Opening) :
    let y := launch g d a
    (beginAll g d (h+1)).time a ≤ (Layer.P.launch g d).time a+
      (beginAll g d h).time (Tower.upper a y)+14*a.1.1.1.1.2+250 := by
  have := upper_time a (launch g d a)
  rw [beginAll]; unfold beside; scalar_time; omega
theorem delete_time (g d h : ℕ) (a : Task) :
    let y := update g d (Tower.step a)
    (deleteAll g d (h+1)).time a ≤ (Layer.P.update g d).time (Tower.step a)+
      (deleteAll g d h).time (Tower.higher a y)+14*a.1.1.1.1.2+250 := by
  have := higher_time a (update g d (Tower.step a))
  rw [deleteAll]; unfold beside step blank Tower.step Tower.blank at *; scalar_time; omega

end
end WM.Tower.P
