import Near.Trace.Buffers
import Near.Driver

/-! All memory-dependent subprograms have the same arithmetic trace on
arbitrary initial arrays. The feasible simple solver is a pure subprogram. -/
namespace WM.Near
open Machine
noncomputable section
variable {p C : ℕ} {f : Solver} {a : Code ℝ f}

theorem feasible_trace (a : Code ℝ f) (i : Input ℝ) (s t : Buckets) :
    (P.feasible a).trace i s=(P.feasible a).trace i t := by
  have ha := (Parallel.collapse_eq i s t).1
  have ht := Parallel.collapse_trace i s t
  simp only [P.feasible,Cmd.trace_bind,Cmd.trace_pure,ha,ht]

theorem best_trace (h : Minimizes a p C) (G : Instance ℝ) (s t : Memory) :
    (P.best a).trace G.input s = (P.best a).trace G.input t := by
  have hu := Mirror.originals_trace G.edges s.2.1 t.2.1
  have ha := (Mirror.built_eq G.edges s.1 t.1).1
  have hc := Mirror.built_trace G.edges s.1 t.1
  let b := Mirror.layout_spec G t.1
  have he := (feasible_eq a b.graph.input s.2.2 t.2.2).1
  have ht := feasible_trace a b.graph.input s.2.2 t.2.2
  have ho := (feasible_spec h b.graph ⟨_,b.liftPerfect (Matching.nil _)⟩ t.2.2).1
  have hd := Mirror.decode_trace b ho (Mirror.stored G s.2.1) (Mirror.stored G t.2.1)
  have hx : (Mirror.built G.input.2 t.1).1 = b.graph.input := rfl
  change (Mirror.built G.input.2 s.1).1=(Mirror.built G.input.2 t.1).1 at ha
  change Mirror.P.built.trace G.input.2 s.1=Mirror.P.built.trace G.input.2 t.1 at hc
  change Mirror.P.originals.trace G.input.2 s.2.1=Mirror.P.originals.trace G.input.2 t.2.1 at hu
  simp only [P.best,Driver.P.free,Cmd.trace_before,Cmd.trace_left,Cmd.trace_right,
    Cmd.trace_seq,Cmd.trace_pure,ha,hc,hu,hx,he,ht]
  exact congrArg (fun z => _ ++ (_ ++ (_ ++ z))) hd

theorem both_trace (h : Minimizes a p C) (G : Instance ℝ) (s t : Memory) :
    (P.both a).trace G.input s = (P.both a).trace G.input t := by
  have he := (best_eq h G s t).1
  have ht := best_trace h G s t
  have he' := (best_eq h (shifted G) (best f G.input s).2 (best f G.input t).2).1
  have ht' := best_trace h (shifted G) (best f G.input s).2 (best f G.input t).2
  have heq : negated (Algo.bonus G.input.2) G.input = (shifted G).input := rfl
  simp only [P.both,Cmd.trace_bind,Cmd.trace_onInput,Cmd.trace_pure,heq,he,he',ht,ht']

end
end WM.Near
