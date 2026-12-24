import Near.Measure
import WeightedMatching.Independence.Driver

/-!
The mirror instance is always feasible by completion of the empty matching.
Consequently neither a feasibility oracle nor a search for a perfect matching
is part of the outer code. The working memory contains only the three
arrays for vertex numbering, restoring records, and parallel edges.
-/
namespace WM.Near
open Machine Machine.Code
noncomputable section

abbrev Buckets := Parallel.Buckets ℝ
abbrev Memory := Driver.Memory Buckets

def feasible (f : Solver) (i : Input ℝ) (s : Buckets) :=
  let b := Parallel.collapse i s
  (some (f (i.1,b.1)),b.2)
def best (f : Solver) := Driver.free (feasible f)

namespace P
variable {f : Solver}
def feasible (a : Code ℝ f) : Cmd ℝ (Near.feasible f) :=
  Parallel.P.collapse.bind (.pure (((arg.fst.fst.pair arg.snd).seq a).unary .some))
def best (a : Code ℝ f) : Cmd ℝ (Near.best f) :=
  Driver.P.free (feasible a)
end P

def feasibleFee (p C : ℕ) := 2^p*(C+500^p)
def bestFee (p C : ℕ) := 2^p*(feasibleFee p C * 4^(p+1) + 2500^p)

variable {f : Solver} {a : Code ℝ f} {p C : ℕ}

theorem feasible_spec (h : Minimizes a p C) (G : Instance ℝ)
    (hp : ∃ m, Perfect G m) (s : Buckets) :
    PerfectAnswer G (feasible f G.input s).1 ∧
      Cost p (feasibleFee p C) G.m ((P.feasible a).time G.input s) := by
  let H := Parallel.graph G (Parallel.winners G.r G.edges s)
  have hb := Parallel.winners_minimal G s
  obtain ⟨m,hm⟩ := hp
  obtain ⟨ho,ht⟩ := h H hb.simple ⟨_,hb.perfect hm⟩
  constructor
  · exact hb.answer ⟨⟨by simp [feasible],fun hn => (hn ⟨_,ho.1⟩).elim⟩,
      fun _ he => Option.some.inj he ▸ ho⟩
  · have hsize : H.m ≤ G.m := List.filter_sublist.length_le
    have hc : Cost p (500^p) G.m (500*(G.m+1)) := Cost.linear p le_rfl
    apply ((ht.increase hsize).add hc).mono
    have hw := Parallel.P.collapse_time G.input s
    change Parallel.P.collapse.time G.input s ≤ 403*G.m+54 at hw
    change _ ≤ a.time (G.input.1,(Parallel.collapse G.input s).1) + _
    unfold P.feasible
    ram_time
    omega

theorem feasible_eq (a : Code ℝ f) (i : Input ℝ) (s t : Buckets) :
    (feasible f i s).1=(feasible f i t).1 ∧
    (P.feasible a).time i s=(P.feasible a).time i t := by
  obtain ⟨ha,hc⟩ := Parallel.collapse_eq i s t
  simp only [feasible,P.feasible,Cmd.time_bind,Cmd.time_pure,ha,hc,and_self]

theorem best_spec (h : Minimizes a p C) (G : Instance ℝ) (s : Memory) :
    Best G.edges wt (best f G.input s).1 ∧
    Cost p (bestFee p C) G.m ((P.best a).time G.input s) := by
  let v := Mirror.layout G.edges s.1
  have ha : Mirror.Layout G v := Mirror.layout_spec G s.1
  have hs := Mirror.stored G s.2.1
  obtain ⟨ho,ht⟩ := feasible_spec h ha.graph ⟨_,ha.liftPerfect (Matching.nil _)⟩ s.2.2
  refine ⟨ha.free hs ho,?_⟩
  have hb := ht.resize (n:=G.m) (a:=4) (by have := ha.graph_size; omega)
  have he : Cost p (2500^p) G.m (2500*(G.m+1)) := Cost.linear p le_rfl
  apply (hb.add he).mono
  have h₁ := Mirror.P.originals_time G.edges s.2.1
  have h₂ := Mirror.P.built_time G s.1
  have h₃ := (Mirror.P.decode_time ho (Mirror.originals G.edges s.2.1)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ ha.graph_size) _)
  change Mirror.P.decode.time (feasible f (Mirror.built G.edges s.1).1 s.2.2).1
    (Mirror.originals G.edges s.2.1) ≤ _ at h₃
  change Mirror.P.originals.time G.edges s.2.1 ≤ 50*G.m+5 at h₁
  change _ ≤ (P.feasible a).time (Mirror.built G.edges s.1).1 s.2.2 + _
  unfold P.best Driver.P.free Cmd.onInput
  ram_time
  simp only [Instance.input]
  omega

theorem best_eq (h : Minimizes a p C) (G : Instance ℝ) (s t : Memory) :
    (best f G.input s).1 = (best f G.input t).1 ∧
    (P.best a).time G.input s = (P.best a).time G.input t := by
  have hu := Mirror.originals_eq G.edges s.2.1 t.2.1
  obtain ⟨ha,hc⟩ := Mirror.built_eq G.edges s.1 t.1
  let b := Mirror.layout_spec G t.1
  obtain ⟨he,ht⟩ := feasible_eq a b.graph.input s.2.2 t.2.2
  have ho := (feasible_spec h b.graph ⟨_,b.liftPerfect (Matching.nil _)⟩ t.2.2).1
  obtain ⟨hd,hd'⟩ := Driver.decode_eq b ho
    (Mirror.stored G s.2.1) (Mirror.stored G t.2.1)
  have hx : (Mirror.built G.input.2 t.1).1 = b.graph.input := rfl
  change (Mirror.built G.input.2 s.1).1=(Mirror.built G.input.2 t.1).1 at ha
  change Mirror.P.built.time G.input.2 s.1=Mirror.P.built.time G.input.2 t.1 at hc
  change Mirror.P.originals.time G.input.2 s.2.1=Mirror.P.originals.time G.input.2 t.2.1 at hu
  simp only [best,P.best,Driver.free,Driver.P.free,Cmd.time_before,Cmd.time_left,Cmd.time_right,
    Cmd.time_seq,ha,hc,hu,hx,he,ht]
  exact ⟨hd,congrArg (fun u => _ + (_ + (_ + (u+5+5)+3)+3)+11) hd'⟩

end
end WM.Near
