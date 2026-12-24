import WeightedMatching.Independence.Step
import WeightedMatching.Independence.Output

namespace WM.HK
open Machine Machine.Code

variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {G : Instance W} {s t : RAM W} {us : List ℕ}

theorem Agree.finish (h : Agree G s t) (hp : Phase G (true,1) (us,[],[])
    (HK.reset (List.range G.l) us s)) :
    let d := job G
    P.takeLast.time (d,us) s=P.takeLast.time (d,us) t ∧
      (takeLast d us s).1=(takeLast d us t).1 := by
  intro d
  obtain ⟨ht,he,hr⟩ := (h.reset (List.range G.l) us).search ⟨by simp⟩ hp (lastLimit d)
  have hu : P.complete.time (d,us) s=P.complete.time (d,us) t := by
    unfold P.complete
    rw [Cmd.time_before,Cmd.time_before,Cmd.time_onInput,Cmd.time_onInput,
      Cmd.time_onInput,Cmd.time_onInput,P.reset_eq _ _ s t]
    exact congrArg (fun u => _ + (_ + u + 4) + 11) ht
  change (complete d us s).1=(complete d us t).1 at he
  change Agree G (complete d us s).2 (complete d us t).2 at hr
  obtain ⟨hh,hv⟩ := hr.output (complete d us t).1
  change P.output.time (d.2.2,_) _=P.output.time (d.2.2,_) _ at hh
  constructor
  · simp only [P.takeLast,Cmd.time_bind,Cmd.time_onInput,he,hh,hu]
  · simp only [takeLast,he]; exact hv

theorem Agree.second (h : Agree G s t) (hr : Ended G (false,height G.l) us s) :
    let d := job G
    P.second.time (d,.inr us) s=P.second.time (d,.inr us) t ∧
      (HK.second d (.inr us) s).1=(HK.second d (.inr us) t).1 := by
  intro d
  obtain ⟨M,hg,hf,_⟩ := end_first hr
  simp only [P.second,P.checkGap,Cmd.time_caseSum,Cmd.time_onInput,Cmd.time_branch,
    Cmd.time_pure,HK.second,checkGap,Sum.elim]
  split
  · rename_i ha
    have hc := short G.l us.length (of_decide_eq_true ha)
    obtain ⟨ht,he⟩ := h.finish (last_start hg.rows hg.stored hf hc).1
    exact ⟨by rw [ht],he⟩
  · exact ⟨rfl,rfl⟩

theorem work_eq (hb : G.l=G.r) (s t : RAM W) :
    let d := job G
    P.work.time d s=P.work.time d t ∧ (work d s).1=(work d t).1 := by
  intro d
  let a := setup (List.range G.l) G.edges s
  let b := setup (List.range G.l) G.edges t
  obtain ⟨ht,he,hr⟩ := (setup_eq hb s t).search ⟨by simp⟩ (first_start hb s).1 (firstLimit d)
  have hu : P.attempt.time d a=P.attempt.time d b := by
    unfold P.attempt
    rw [Cmd.time_onInput,Cmd.time_onInput]
    exact congrArg (fun u => _ + u + 4) ht
  change (attempt d a).1=(attempt d b).1 at he
  change Agree G (attempt d a).2 (attempt d b).2 at hr
  obtain ⟨⟨v,z,hv,hz⟩,_⟩ := P.attempt_spec hb s
  change attempt d a=(.inr v,z) at hv
  have ha : (attempt d a).1=.inr v := congrArg Prod.fst hv
  have hc : (attempt d b).1=.inr v := he.symm.trans ha
  have hh : Ended G (false,height G.l) v (attempt d a).2 := by rw [hv]; exact hz
  obtain ⟨hs,hs'⟩ := hr.second hh
  constructor
  · unfold P.work
    simp only [Cmd.time_before,Cmd.time_onInput,Cmd.time_bind]
    rw [P.setup_eq _ _ s t]
    change _ + (P.attempt.time d a + P.second.time (d,(attempt d a).1) (attempt d a).2 + 4)+11 =
      _ + (P.attempt.time d b + P.second.time (d,(attempt d b).1) (attempt d b).2 + 4)+11
    rw [ha,hc,hu,hs]
  · change (second d (attempt d a).1 (attempt d a).2).1=(second d (attempt d b).1 (attempt d b).2).1
    rw [ha,hc]
    exact hs'

theorem solve_eq (G : Instance W) (s t : RAM W) :
    (solve G.input s).1=(solve G.input t).1 ∧ P.solve.time G.input s=P.solve.time G.input t := by
  simp only [P.solve,P.gated,Cmd.time_bind,Cmd.time_branch,Cmd.time_onInput,Cmd.time_pure,
    solve,gated]
  split
  · rename_i ha
    have hb : G.l=G.r := by
      simp only [allowed,Instance.input,Bool.and_eq_true,decide_eq_true_eq] at ha
      exact ha.1
    obtain ⟨ht,he⟩ := work_eq hb s t
    exact ⟨he,congrArg (fun u => _ + (_ + (_ + u + 4)+1)+4) ht⟩
  · exact ⟨rfl,rfl⟩

end WM.HK
