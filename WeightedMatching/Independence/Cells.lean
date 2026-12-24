import WeightedMatching.Independence.Scans
import WeightedMatching.Independence.Loops
import WeightedMatching.HK.Theorem

namespace WM.HK
open Machine Machine.Code

variable {W : Type}

structure Agree (G : Instance W) (s t : RAM W) : Prop where
  left : ∀ u<G.l, s.1 u=t.1 u
  right : ∀ v<G.r, s.2 v=t.2 v

variable {G : Instance W} {s t : RAM W}

theorem Agree.edit (h : Agree G s t) (i : ℕ) (f : Node W → Node W) :
    Agree G (put s.1 i (f (s.1 i)),s.2) (put t.1 i (f (t.1 i)),t.2) := by
  refine ⟨fun u hu => ?_,h.right⟩
  by_cases hi : u=i
  · subst i; simp only [get_put,h.left _ hu]
  · simp only [get_ne hi,h.left _ hu]

theorem Agree.occupy (h : Agree G s t) (e : Edge W) :
    Agree G (HK.occupy s e) (HK.occupy t e) := by
  refine ⟨h.left,fun u hu => ?_⟩
  simp only [HK.occupy,put,h.right u hu]

theorem Agree.cut (h : Agree G s t) (u : ℕ) : Agree G (HK.cut s u) (HK.cut t u) :=
  h.edit u (fun a => (a.1,a.2.1.tail,a.2.2))

theorem Agree.raise (h : Agree G s t) (u : ℕ) : Agree G (HK.raise s u) (HK.raise t u) :=
  h.edit u (fun a => (a.1+1,a.2.2,a.2.2))

theorem Agree.enter (h : Agree G s t) (m : Mode) (u : ℕ) :
    Agree G (HK.enter m s u) (HK.enter m t u) := by
  unfold HK.enter
  split
  · exact h.edit u (fun a => (1,a.2))
  · exact h

theorem Agree.retreat (h : Agree G s t) (m : Mode) (u : ℕ) :
    Agree G (HK.retreat m s u) (HK.retreat m t u) := by
  unfold HK.retreat
  split
  · exact h
  · exact h.raise _

theorem Agree.reset (h : Agree G s t) (vs us : List ℕ) :
    Agree G (HK.reset vs us s) (HK.reset vs us t) := by
  induction vs using List.reverseRecOn with
  | nil => exact h
  | append_singleton vs i ih =>
    unfold HK.reset at *
    rw [List.foldl_append,List.foldl_append]
    exact ih.edit i (fun a => (startLabel us i,a.2.2,a.2.2))

theorem Agree.restart (h : Agree G s t) (m : Mode) (vs us : List ℕ) :
    Agree G (HK.restart m vs us s) (HK.restart m vs us t) := by
  unfold HK.restart
  split
  · exact h.reset _ _
  · exact h

theorem setup_eq (hb : G.l=G.r) (s t : RAM W) :
    Agree G (setup (List.range G.l) G.edges s) (setup (List.range G.l) G.edges t) := by
  unfold setup
  generalize G.edges = E
  induction E using List.reverseRecOn with
  | nil =>
    refine ⟨fun u hu => ?_,fun u hu => ?_⟩
    · exact (wiped _ (List.mem_range.mpr hu)).1.trans (wiped _ (List.mem_range.mpr hu)).1.symm
    · have hv := List.mem_range.mpr (hu.trans_eq hb.symm)
      exact (wiped _ hv).2.trans (wiped _ hv).2.symm
  | append_singleton l e ih =>
    rw [List.foldl_append,List.foldl_append]
    exact ih.edit (src e) (fun a => (0,e::a.2.2,e::a.2.2))

namespace P
variable [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

theorem setup_eq (vs : List ℕ) (E : Edges W) (s t : RAM W) :
    setup.time (vs,E) s=setup.time (vs,E) t := by
  have hw : wipe.time vs s=wipe.time vs t := by
    unfold wipe
    apply Cmd.each_const
    intros; unfold clear set; cell_time
  rw [setup,Cmd.time_before,Cmd.time_before,Cmd.time_onInput,Cmd.time_onInput,hw]
  congr 2
  apply Cmd.each_const
  intros; unfold install get set; cell_time

theorem reset_eq (vs us : List ℕ) (s t : RAM W) : reset.time (vs,us) s=reset.time (vs,us) t := by
  unfold reset
  apply Cmd.each_const
  intros; unfold resetOne get set; cell_time

theorem restart_eq (x : Config) (us : List ℕ) (s t : RAM W) :
    restart.time (x,us) s=restart.time (x,us) t := by
  unfold restart
  cell_time
  rw [reset_eq _ _ s t]

end P
end WM.HK
