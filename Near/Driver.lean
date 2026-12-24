import Near.Free
import Near.Adjust

/-! Two free-size optimizations yield both requested answers.
Each one recomputes its own representatives for parallel edges. -/
namespace WM.Near
open Machine Machine.Code
noncomputable section

abbrev Pack := ((Input ℝ × ℝ) × EList) × EList
def answer (x : Pack) : Answers ℝ :=
  (check x.1.1.1.1 (invert x.1.1.2 x.2),x.1.2)

def both (f : Solver) (i : Input ℝ) (s : Memory) :=
  let b := Algo.bonus i.2
  let m := best f i s
  let r := best f (negated b i) m.2
  (answer (((i,b),m.1),r.1),r.2)

namespace P
variable {f : Solver}

def answer : Code ℝ Near.answer :=
  ((arg.fst.fst.fst.fst.pair ((arg.fst.fst.snd.pair arg.snd).seq invert)).seq check).pair arg.fst.snd

def both (a : Code ℝ f) : Cmd ℝ (Near.both f) :=
  (Cmd.pure (arg.snd.seq Program.bonus)).bind <|
    (Cmd.onInput arg.fst (best a)).bind <|
      (Cmd.onInput (arg.fst.seq negated) (best a)).bind <|
        .pure answer

theorem answer_time (x : Pack) : answer.time x ≤ 145*x.2.length+135 := by
  have := invert_time x.1.1.2 x.2
  have hh := check_time x.1.1.1.1 (Near.invert x.1.1.2 x.2)
  rw [show (Near.invert x.1.1.2 x.2).length = x.2.length from List.length_map _] at hh
  unfold answer; scalar_time; omega

theorem both_time (a : Code ℝ f) (i : Input ℝ) (s : Memory) :
    let b := Algo.bonus i.2
    let m := Near.best f i s
    let r := Near.best f (Near.negated b i) m.2
    (both a).time i s ≤ (best a).time i s + (best a).time (Near.negated b i) m.2 +
      200*i.2.length + 145*r.1.length + 250 := by
  have := Program.bonus_time i.2
  have := negated_time i (Algo.bonus i.2)
  have := answer_time (((i,Algo.bonus i.2),(Near.best f i s).1),
    (Near.best f (Near.negated (Algo.bonus i.2) i) (Near.best f i s).2).1)
  unfold both
  simp only [Cmd.time_bind,Cmd.time_pure,Cmd.time_onInput]
  scalar_time
  dsimp only at *
  omega

end P

def driverFee (p C : ℕ) :=
  2^p*(2^p*(bestFee p C + bestFee p C) + 500^p)

variable {p C : ℕ} {f : Solver} {a : Code ℝ f}

theorem both_spec (h : Minimizes a p C) (G : Instance ℝ) (s : Memory) :
    CorrectAnswers G (both f G.input s).1 ∧
      Cost p (driverFee p C) G.m ((P.both a).time G.input s) := by
  let m := best f G.input s
  let r := best f (shifted G).input m.2
  obtain ⟨h₁,ht⟩ := best_spec h G s
  obtain ⟨h₂,hu⟩ := best_spec h (shifted G) m.2
  refine ⟨⟨correct_shift h₂,h₁⟩,?_⟩
  rw [shifted_size] at hu
  have hl : r.1.length ≤ (shifted G).m := h₂.1.length_le_edges
  rw [shifted_size] at hl
  have he : Cost p (500^p) G.m (500*(G.m+1)) := Cost.linear p le_rfl
  apply ((ht.add hu).add he).mono
  apply (P.both_time a G.input s).trans
  change _ + 200*G.m + 145*r.1.length + 250 ≤ _
  have heq : negated (Algo.bonus G.input.2) G.input = (shifted G).input := rfl
  dsimp only [m] at *
  rw [heq]
  omega

theorem independent (h : Minimizes a p C) (G : Instance ℝ) (s t : Memory) :
    (P.both a).observe G.input s = (P.both a).observe G.input t := by
  obtain ⟨he,ht⟩ := best_eq h G s t
  obtain ⟨he',ht'⟩ := best_eq h (shifted G)
    (best f G.input s).2 (best f G.input t).2
  have heq : negated (Algo.bonus G.input.2) G.input = (shifted G).input := rfl
  have out : (both f G.input s).1=(both f G.input t).1 := by
    simp only [both,heq,he,he']
  have cost : (P.both a).time G.input s=(P.both a).time G.input t := by
    simp only [P.both,Cmd.time_bind,Cmd.time_onInput,Cmd.time_pure,heq,he,he',ht,ht']
  simp only [Cmd.observe,Cmd.value]
  exact congrArg₂ Run.mk out cost

end
end WM.Near
