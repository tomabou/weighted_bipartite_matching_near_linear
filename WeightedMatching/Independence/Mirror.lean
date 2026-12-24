import WeightedMatching.Independence.Scans
import WeightedMatching.Mirror.Decode

namespace WM.Mirror
open Machine Machine.Code

def Agree (k : List ℕ) (s t : Map) := ∀ i ∈ k, s i = t i

theorem assign_eq (k : List ℕ) (s t : Map) :
    (P.assign (W:=ℝ)).time k s = (P.assign (W:=ℝ)).time k t ∧
    (assign k s).1 = (assign k t).1 ∧ Agree k (assign k s).2 (assign k t).2 := by
  have hh : (Cmd.each arg P.erase (W:=ℝ)).time k s = (Cmd.each arg P.erase (W:=ℝ)).time k t := by
    apply Cmd.each_const
    intros; unfold P.erase; mirror_time
  rw [P.assign,Cmd.time_before,Cmd.time_before,hh]
  have h₀ : Agree k (k.foldl erase s) (k.foldl erase t) :=
    fun _ hi => (erased _ hi).trans (erased _ hi).symm
  have hg := Cmd.scan_eq arg (.atom .zeroI) (P.step (W:=ℝ)) k (Agree k) h₀
  suffices h :
      (Cmd.scan arg (.atom .zeroI) (P.step (W:=ℝ))).time k (k.foldl erase s) =
        (Cmd.scan arg (.atom .zeroI) P.step).time k (k.foldl erase t) ∧
        (assign k s).1 = (assign k t).1 ∧ Agree k (assign k s).2 (assign k t).2 from
    ⟨congrArg (fun a => (Cmd.each arg P.erase (W:=ℝ)).time k t+a+11) h.1,h.2⟩
  apply hg
  intro i hi a u v h
  have he := h i hi
  constructor
  · unfold P.step; mirror_time
    rw [he]
  · unfold insertKey
    simp only [he]
    split
    · exact ⟨rfl,h⟩
    · refine ⟨rfl,fun j hj => ?_⟩
      simp only [put,h j hj]

variable {E : Edges ℝ} {s t : Map}

theorem send_eq (n : ℕ) (h : Agree (keys E) s t) :
    P.send.time (E,n) s = P.send.time (E,n) t ∧ make (n,s) E = make (n,t) E := by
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
  refine ⟨?_,by simp only [make,edges,ha,hb]⟩
  have hf' : (Cmd.readMap arg.fst P.forward).time (E,n) s =
      (Cmd.readMap arg.fst P.forward).time (E,n) t := by
    apply Cmd.readMap_eq
    intro e he
    refine ⟨hf _ he,?_⟩
    unfold P.forward P.rank; mirror_time
  have hr' : (Cmd.readMap arg.fst P.reverse).time (E,n) s =
      (Cmd.readMap arg.fst P.reverse).time (E,n) t := by
    apply Cmd.readMap_eq
    intro e he
    refine ⟨hr _ he,?_⟩
    unfold P.reverse P.rank; mirror_time
  unfold P.send
  simp only [Cmd.time_bind,Cmd.time_onInput,Cmd.time_pure,reading,hf',hr',ha,hb]

theorem built_eq (E : Edges ℝ) (s t : Map) :
    (built E s).1=(built E t).1 ∧ P.built.time E s = P.built.time E t := by
  obtain ⟨ht,hn,ha⟩ := assign_eq (keys E) s t
  obtain ⟨hu,hv⟩ := send_eq (layout E t).1 ha
  change (layout E s).1=(layout E t).1 at hn
  change make ((layout E t).1,(layout E s).2) E=make (layout E t) E at hv
  constructor
  · rw [← hn] at hv
    exact hv
  · simp only [P.built,P.layout,Cmd.time_bind,Cmd.time_onInput,ht,hn]
    unfold layout at hu ⊢; rw [hu]

theorem originals_eq (E : Edges ℝ) (s t : Originals ℝ) :
    P.originals.time E s = P.originals.time E t := by
  unfold P.originals
  apply Cmd.each_const
  intros; mirror_time

theorem project_eq {G : Instance ℝ} {s t : Originals ℝ} (hs : Saved G s) (ht : Saved G t)
    {a : Index} {X : Edges ℝ} (hx : Matching (edges a G.edges) X) :
    project 0 s X = project 0 t X ∧ P.project.time X s = P.project.time X t := by
  have fin (e : Edge ℝ) (he : e ∈ X.filter (select 0)) : original s e = original t e := by
    obtain ⟨hu,hv⟩ := forward_of_select hs (hx.sub (List.mem_filter.mp he).1)
      (List.mem_filter.mp he).2
    exact (ht.fwd a hu).symm.trans (congrArg (original t) hv)
  refine ⟨List.map_congr_left fin,?_⟩
  apply Cmd.readMap_eq
  intro e he
  refine ⟨fin e he,?_⟩
  unfold P.original; mirror_time

end WM.Mirror
