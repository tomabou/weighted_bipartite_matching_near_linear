import Near.Trace.Scans
import WeightedMatching.Independence.Mirror
import WeightedMatching.Independence.Parallel

/-!
# The outer arrays are initialized before use

Only the addresses of input keys are relevant. These lemmas compare the
actual recorded scalar operands and results, in the order of evaluation.
-/
namespace WM.Mirror
open Machine Machine.Code

theorem assign_trace (k : List ℕ) (s t : Map) :
    (P.assign (W:=ℝ)).trace k s = (P.assign (W:=ℝ)).trace k t := by
  have hh : (Cmd.each arg P.erase (W:=ℝ)).trace k s =
      (Cmd.each arg P.erase (W:=ℝ)).trace k t := by
    apply Cmd.trace_each_const
    intros
    simp only [P.erase,Cmd.trace_onInput,Cmd.trace_write]
  rw [P.assign,Cmd.trace_before,Cmd.trace_before,hh]
  have h₀ : Agree k (k.foldl erase s) (k.foldl erase t) :=
    fun _ hi => (erased _ hi).trans (erased _ hi).symm
  refine congrArg (_ ++ ·) (Cmd.trace_scan arg (.atom .zeroI) (P.step (W:=ℝ)) k (Agree k) h₀ ?_).1
  intro i hi a u v h
  have he := h i hi
  constructor
  · simp only [P.step,Cmd.trace_bind,Cmd.trace_onInput,Cmd.trace_read,Cmd.trace_branch,
      Cmd.trace_pure,Cmd.trace_before,Cmd.trace_write,he]
  · unfold insertKey
    simp only [he]
    split
    · exact ⟨rfl,h⟩
    · refine ⟨rfl,fun j hj => ?_⟩
      simp only [put,h j hj]

variable {E : Edges ℝ} {s t : Map}

theorem send_trace (n : ℕ) (h : Agree (keys E) s t) :
    P.send.trace (E,n) s = P.send.trace (E,n) t := by
  have ends (e : Edge ℝ) (he : e ∈ E) :
      L (n,s) e=L (n,t) e ∧ R (n,s) e=R (n,t) e := by
    simp only [L,R,rank,h _ ((keys_mem _ _).mpr ⟨e,he,Or.inl rfl⟩),
      h _ ((keys_mem _ _).mpr ⟨e,he,Or.inr rfl⟩)]
    exact ⟨trivial,trivial⟩
  have hf (e : Edge ℝ) (he : e ∈ E) : forward (n,s) e=forward (n,t) e := by
    rw [forward,forward,(ends e he).1,(ends e he).2]
  have hr (e : Edge ℝ) (he : e ∈ E) : reverse (n,s) e=reverse (n,t) e := by
    rw [reverse,reverse,(ends e he).1,(ends e he).2]
  have ha := List.map_congr_left hf
  have hb := List.map_congr_left hr
  have hf' : (Cmd.readMap arg.fst P.forward).trace (E,n) s =
      (Cmd.readMap arg.fst P.forward).trace (E,n) t := by
    apply Cmd.trace_readMap
    intro e he
    refine ⟨hf _ he,?_⟩
    have hl : s (Direct.left e.2.1) = t (Direct.left e.2.1) :=
      h _ ((keys_mem _ _).mpr ⟨e,he,Or.inl rfl⟩)
    have hd : s (Direct.right e.2.2.1) = t (Direct.right e.2.2.1) :=
      h _ ((keys_mem _ _).mpr ⟨e,he,Or.inr rfl⟩)
    simp only [P.forward,P.rank,Cmd.trace_bind,Cmd.trace_seq,Cmd.trace_read,Cmd.trace_pure,rank,hl,hd]
  have hr' : (Cmd.readMap arg.fst P.reverse).trace (E,n) s =
      (Cmd.readMap arg.fst P.reverse).trace (E,n) t := by
    apply Cmd.trace_readMap
    intro e he
    refine ⟨hr _ he,?_⟩
    have hl : s (Direct.left e.2.1) = t (Direct.left e.2.1) :=
      h _ ((keys_mem _ _).mpr ⟨e,he,Or.inl rfl⟩)
    have hd : s (Direct.right e.2.2.1) = t (Direct.right e.2.2.1) :=
      h _ ((keys_mem _ _).mpr ⟨e,he,Or.inr rfl⟩)
    simp only [P.reverse,P.rank,Cmd.trace_bind,Cmd.trace_seq,Cmd.trace_read,Cmd.trace_pure,rank,hl,hd]
  simp only [P.send,Cmd.trace_bind,Cmd.trace_onInput,Cmd.trace_pure,reading,hf',hr',ha,hb]

theorem built_trace (E : Edges ℝ) (s t : Map) :
    P.built.trace E s = P.built.trace E t := by
  obtain ⟨_,hn,ha⟩ := assign_eq (keys E) s t
  have hu := send_trace (layout E t).1 ha
  have ht := assign_trace (keys E) s t
  simp only [P.built,P.layout,Cmd.trace_bind,Cmd.trace_onInput,ht,layout,hn]
  exact congrArg (_ ++ ·) hu

theorem originals_trace (E : Edges ℝ) (s t : Originals ℝ) :
    P.originals.trace E s = P.originals.trace E t := by
  unfold P.originals
  apply Cmd.trace_each_const
  intros
  simp only [Cmd.trace_onInput,Cmd.trace_write]

theorem project_trace {G : Instance ℝ} {u v : Originals ℝ} (hu : Saved G u) (hv : Saved G v)
    {a : Index} {X : Edges ℝ} (hx : Matching (edges a G.edges) X) :
    P.project.trace X u = P.project.trace X v := by
  apply Cmd.trace_readMap
  intro e he
  obtain ⟨hw,ht⟩ := forward_of_select hu (hx.sub (List.mem_filter.mp he).1)
    (List.mem_filter.mp he).2
  refine ⟨(hv.fwd a hw).symm.trans (congrArg (original v) ht),?_⟩
  simp only [P.original,Cmd.trace_onInput,Cmd.trace_read]

theorem decode_trace {G : Instance ℝ} {a : Index} (h : Layout G a) {o : Option (Edges ℝ)}
    (ho : PerfectAnswer h.graph o) {u v : Originals ℝ} (hu : Saved G u) (hv : Saved G v) :
    P.decode.trace o u = P.decode.trace o v := by
  simp only [P.decode,Cmd.trace_changeFun,Cmd.trace_caseOpt,Cmd.trace_pure,Cmd.trace_onInput]
  cases o with
  | none => rfl
  | some M =>
    have hc := project_trace hu hv (a:=a) (ho.2 M rfl).1.toMatching
    simp only [Option.elim,hc]

end WM.Mirror

namespace WM.Parallel
open Machine Machine.Code

theorem collapse_trace (i : Input ℝ) (s t : Buckets ℝ) :
    P.collapse.trace i s = P.collapse.trace i t := by
  have hw := winners_eq i.1.2 i.2 s t
  have hk (e : Edge ℝ) (he : e ∈ i.2) :
      keep i.1.2 (winners i.1.2 i.2 s) e = keep i.1.2 (winners i.1.2 i.2 t) e := by
    rw [keep,keep,hw e he]
  have hm : P.winners.trace i s = P.winners.trace i t := by
    rw [P.winners,Cmd.trace_before,Cmd.trace_before]
    apply congrArg₂ List.append
    · apply Cmd.trace_each_const
      intros
      simp only [P.seed,Cmd.trace_onInput,Cmd.trace_write]
    · apply Cmd.trace_each _ _ _ (Agree i.1.2 i.2) (seeded_eq i.1.2 i.2 s t)
      intro e he u v h
      have ha := List.mem_reverse.mp he
      refine ⟨?_,h.improve ha⟩
      have hh : u (address i.1.2 e) = v (address i.1.2 e) := h e ha
      simp only [P.improve,Cmd.trace_changeFun,Cmd.trace_bind,
        Cmd.trace_read,Cmd.trace_branch,Cmd.trace_seq,Cmd.trace_pure,P.seed,Cmd.trace_write,hh]
  rw [P.collapse,Cmd.trace_before,Cmd.trace_before,hm]
  refine congrArg (_ ++ ·) ?_
  unfold P.subset
  apply Cmd.trace_readFilter
  intro e he
  refine ⟨hk e he,?_⟩
  simp only [P.keep,Cmd.trace_bind,Cmd.trace_onInput,Cmd.trace_read,Cmd.trace_pure,hw e he]

end WM.Parallel
