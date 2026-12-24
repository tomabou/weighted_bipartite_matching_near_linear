import WeightedMatching.Parallel.Programs
import WeightedMatching.Independence.Scans

namespace WM.Parallel
open Machine Machine.Code
variable {W : Type} {s t : Buckets W} {r : ℕ} {E : Edges W} {e : Edge W}

def Agree (r : ℕ) (E : Edges W) (s t : Buckets W) :=
  ∀ e ∈ E, s (address r e) = t (address r e)

theorem seeded_eq (r : ℕ) (E : Edges W) (s t : Buckets W) :
    Agree r E (E.foldl (seed r) s) (E.foldl (seed r) t) := by
  induction E using List.reverseRecOn with
  | nil => simp [Agree]
  | append_singleton l a ih =>
    intro e he
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,seed]
    by_cases h : address r e = address r a
    · rw [h,get_put,get_put]
    · rw [get_ne h,get_ne h]
      exact ih _ ((List.mem_append.mp he).resolve_right
        (fun he => h (congrArg _ (List.mem_singleton.mp he))))

variable [LinearOrder W]

theorem Agree.improve (h : Agree r E s t) (he : e ∈ E) :
    Agree r E (Parallel.improve r s e) (Parallel.improve r t e) := by
  unfold Parallel.improve
  rw [h _ he]; split
  · intro a ha
    unfold seed
    by_cases hh : address r a = address r e
    · rw [hh,get_put,get_put]
    · rw [get_ne hh,get_ne hh]; exact h _ ha
  · exact h

theorem winners_eq (r : ℕ) (E : Edges W) (s t : Buckets W) :
    Agree r E (winners r E s) (winners r E t) := by
  suffices ∀ l : Edges W, l ⊆ E →
      Agree r E (l.foldl (improve r) (E.foldl (seed r) s))
        (l.foldl (improve r) (E.foldl (seed r) t)) from
    this E.reverse (fun _ h => List.mem_reverse.mp h)
  intro l
  induction l using List.reverseRecOn with
  | nil => exact fun _ => seeded_eq r E s t
  | append_singleton l a ih =>
    intro hl
    rw [List.foldl_append,List.foldl_append]
    exact (ih (fun _ ha => hl (List.mem_append_left _ ha))).improve (hl (by simp))

variable [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W]

theorem collapse_eq (i : Input W) (s t : Buckets W) :
    (collapse i s).1 = (collapse i t).1 ∧ P.collapse.time i s = P.collapse.time i t := by
  have hw := winners_eq i.1.2 i.2 s t
  have hk (e : Edge W) (he : e ∈ i.2) :
      keep i.1.2 (winners i.1.2 i.2 s) e = keep i.1.2 (winners i.1.2 i.2 t) e := by
    rw [keep,keep,hw e he]
  constructor
  · exact List.filter_congr hk
  have hm : P.winners.time i s = P.winners.time i t := by
    rw [P.winners,Cmd.time_before,Cmd.time_before]
    congr 2
    · apply Cmd.each_const
      intros; unfold P.seed; ram_time
    · apply Cmd.each_time_eq _ _ _ (Agree i.1.2 i.2) (seeded_eq i.1.2 i.2 s t)
      intro e he u v h
      have ha := List.mem_reverse.mp he
      refine ⟨?_,h.improve ha⟩
      have hh : u (address i.1.2 e) = v (address i.1.2 e) := h e ha
      unfold P.improve Cmd.onInput
      ram_time
      rw [hh]
      unfold P.seed
      ram_time
  rw [P.collapse,Cmd.time_before,Cmd.time_before,hm]
  congr 2
  unfold P.subset
  apply Cmd.readFilter_eq
  intro e he
  refine ⟨hk e he,?_⟩
  unfold P.keep Cmd.onInput
  ram_time

end WM.Parallel
