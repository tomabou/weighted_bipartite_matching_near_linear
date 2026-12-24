import WeightedMatching.Independence.Parallel
import WeightedMatching.Independence.Mirror
import WeightedMatching.Independence.Search
import WeightedMatching.Driver.Theorem

namespace WM.Driver
open Machine Machine.Code

variable {G : Instance ℝ} {b : Bound}
variable {f : RedFn Unit} {p : Cmd ℝ f}

theorem choose_eq (hr : Reduces p b) (hs : Simple G) {o : Option (Edges ℝ)}
    (ho : Feasible G o) (s t : Aux Unit) :
    (choose f G.input o s).1=(choose f G.input o t).1 ∧
      (P.choose p).time (G.input,o) s=(P.choose p).time (G.input,o) t := by
  obtain ⟨⟨⟩,s⟩ := s
  obtain ⟨⟨⟩,t⟩ := t
  simp only [P.choose,Cmd.time_caseOpt,choose]
  cases o with
  | none => simp only [Option.elim,Cmd.time_pure,and_self]
  | some M =>
    have h := (hr G M hs ho ()).1
    obtain ⟨ha,hc⟩ := HK.solve_eq (G.restrict h.sub) s t
    refine ⟨ha,?_⟩
    change HK.P.solve.time (G.input.1,(f (G.input,M) ()).1) s =
      HK.P.solve.time (G.input.1,(f (G.input,M) ()).1) t at hc
    simp only [Option.elim,P.recover,Cmd.time_onInput,Cmd.time_bind,Cmd.time_left,
      Cmd.time_right,hc]

theorem simple_eq (hr : Reduces p b) (hs : Simple G) (s t : Aux Unit) :
    (simple f G.input s).1=(simple f G.input t).1 ∧
      (P.simple p).time G.input s=(P.simple p).time G.input t := by
  obtain ⟨ha,hc⟩ := HK.solve_eq G s.2 t.2
  obtain ⟨he,ht⟩ := choose_eq hr hs (HK.P.solve_spec G t.2).1
    (s.1,(HK.solve G.input s.2).2) (t.1,(HK.solve G.input t.2).2)
  simp only [P.simple,Cmd.time_bind,Cmd.time_right,simple,ha,hc,he,ht]
  exact ⟨trivial,trivial⟩

theorem perfect_eq (hr : Reduces p b) (G : Instance ℝ) (s t : Space Unit) :
    (perfect f G.input s).1=(perfect f G.input t).1 ∧
      (P.perfect p).time G.input s=(P.perfect p).time G.input t := by
  obtain ⟨ha,hc⟩ := Parallel.collapse_eq G.input s.1 t.1
  obtain ⟨he,ht⟩ := simple_eq hr (Parallel.winners_minimal G t.1).simple s.2 t.2
  simp only [P.perfect,Cmd.time_bind,Cmd.time_left,Cmd.time_right,Cmd.time_onInput,
    perfect,ha,hc]
  exact ⟨he,congrArg (fun u => _ + (_ + (u+5) + 4) + 4) ht⟩

theorem decode_eq {a : Mirror.Index} (h : Mirror.Layout G a) {o : Option (Edges ℝ)}
    (ho : PerfectAnswer h.graph o) {s t : Mirror.Originals ℝ}
    (hs : Mirror.Saved G s) (ht : Mirror.Saved G t) :
    o.elim [] (fun X => Mirror.project 0 s X) = o.elim [] (fun X => Mirror.project 0 t X) ∧
      Mirror.P.decode.time o s = Mirror.P.decode.time o t := by
  simp only [Mirror.P.decode,Cmd.time_changeFun,Cmd.time_caseOpt,Cmd.time_pure,Cmd.time_onInput]
  cases o with
  | none => exact ⟨rfl,rfl⟩
  | some M =>
    obtain ⟨he,hc⟩ := Mirror.project_eq hs ht (a:=a) (ho.2 M rfl).1.toMatching
    exact ⟨he,by simp only [Option.elim,hc]⟩

theorem free_eq (hr : Reduces p b) (hb : Increasing b) (G : Instance ℝ)
    (s t : Memory (Space Unit)) :
    (free (perfect f) G.input s).1=(free (perfect f) G.input t).1 ∧
      (P.free (P.perfect p)).time G.input s=(P.free (P.perfect p)).time G.input t := by
  have hu := Mirror.originals_eq G.edges s.2.1 t.2.1
  obtain ⟨ha,hc⟩ := Mirror.built_eq G.edges s.1 t.1
  let a := Mirror.layout_spec G t.1
  obtain ⟨he,ht⟩ := perfect_eq hr a.graph s.2.2 t.2.2
  obtain ⟨hd,hd'⟩ := decode_eq a (perfect_spec hr hb a.graph t.2.2).1
    (Mirror.stored G s.2.1) (Mirror.stored G t.2.1)
  have hx : (Mirror.built G.input.2 t.1).1 = a.graph.input := rfl
  change (Mirror.built G.input.2 s.1).1=(Mirror.built G.input.2 t.1).1 at ha
  change Mirror.P.built.time G.input.2 s.1=Mirror.P.built.time G.input.2 t.1 at hc
  change Mirror.P.originals.time G.input.2 s.2.1=Mirror.P.originals.time G.input.2 t.2.1 at hu
  simp only [free,P.free,Cmd.time_before,Cmd.time_left,Cmd.time_right,
    Cmd.time_seq,ha,hc,hu,hx,he,ht]
  exact ⟨hd,congrArg (fun u => _ + (_ + (_ + (u+5+5)+3)+3)+11) hd'⟩

theorem both_eq (hr : Reduces p b) (hb : Increasing b) (G : Instance ℝ)
    (s t : Memory (Space Unit)) :
    (both (perfect f) G.input s).1=(both (perfect f) G.input t).1 ∧
      (P.both (P.perfect p)).time G.input s=(P.both (P.perfect p)).time G.input t := by
  obtain ⟨ha,hc⟩ := perfect_eq hr G s.2.2 t.2.2
  obtain ⟨he,ht⟩ := free_eq hr hb G (s.1,s.2.1,(perfect f G.input s.2.2).2)
    (t.1,t.2.1,(perfect f G.input t.2.2).2)
  simp only [both,P.both,Cmd.time_right,Cmd.time_bind,Cmd.time_onInput,Cmd.time_pure,
    ha,hc,he,ht]
  exact ⟨trivial,trivial⟩

end WM.Driver
