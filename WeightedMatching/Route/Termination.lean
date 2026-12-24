import WeightedMatching.Route.TimeBound

namespace WM.Route
open Machine Trie
variable {x : Settings} {V : Verts} {E : Edges} {l z : Source} {t : Slots} {s : State}
  {i v B : ℕ} {a : Token} {d : Dart} {p : Path} {r : Rows}

theorem Ok.removed (h : Ok x V E l t s) (hl : ∀ a ∈ l, a.1 ∈ V)
    (hz : todo s = a::z) (s' : State) (hr : rows s' = rows s)
    (ht : todo s' = (todo s).tail) : progress x V l s < progress x V l s' := by
  have ha := hl _ ((h.tail hz).mem_iff.mp List.mem_cons_self)
  have hs := (h.path _ _ hz).order.1
  have hd := h.valid.bound _ ha
  have hc := h.count
  rw [hz,List.length_cons] at hc
  rw [progress,progress,ht,hz,List.tail_cons,List.length_cons,hr,
    show l.length-z.length = l.length-(z.length+1)+1 by omega, Nat.mul_succ (height x+2)]
  omega

variable (g : Layout x V E) (hl : ∀ a ∈ l, a.1 ∈ V)
include g hl

theorem Ok.one (h : Ok x V E l t s) (hz : todo s = a::z) :
    Ok x V E l t (go x s a) ∧ progress x V l s < progress x V l (go x s a) := by
  let i := active a.1 (stack s)
  obtain ⟨_,hv,_⟩ := h.cursor hl g hz (show i = _ from rfl)
  unfold go
  dsimp only [decide_eq_true_eq]
  by_cases hh : height x+1 ≤ ht x (rows s) a.1
  · rw [if_pos (decide_eq_true hh)]
    exact ⟨h.failed hz hh,h.removed hl hz _ rfl rfl⟩
  rw [if_neg (by simpa using hh)]
  change Ok _ _ _ _ _ ((slots x (room s) i).head?.elim _ _) ∧ _
  have hh' : ht x (rows s) a.1 ≤ height x := by omega
  cases hs : slots x (room s) i with
  | cons j b =>
    exact ⟨h.accept g hl hz rfl hs hh',h.removed hl hz _ rfl rfl⟩
  | nil =>
    simp only [List.head?_nil,Option.elim_none,examine]
    cases hr : left x (rows s) i with
    | nil =>
      refine ⟨h.lifted g hl hz rfl hr hh' hs,?_⟩
      change progress x V l s < progress x V l (climb x s i)
      have := raise_increases g _ hv hr
      simp only [progress,climb,rows,todo,stack,List.length_tail] at *
      omega
    | cons d p =>
      simp only [List.head?_cons,Option.elim_some]
      split
      · next he =>
        refine ⟨h.advance g hl hz rfl hr he,?_⟩
        change progress x V l s < progress x V l (push s d)
        simp only [progress,rows,push,todo,stack,List.length_cons]
        omega
      · next he =>
        refine ⟨h.ignore g hl hz rfl hr he hs,?_⟩
        change progress x V l s < progress x V l (discard x s i)
        have := skip_increases g h hv hr
        simp only [progress,discard,rows,todo,stack] at *
        omega

theorem complete (hb : Budget x V t B) (m : ℕ) (s : State)
    (h : Ok x V E l t s) (hm : fuel (height x) B l.length ≤ progress x V l s+m+1) :
    ∃ y, iterate (step x) (m+1) s = .inr y ∧ Ok x V E l t y ∧ todo y = [] := by
  induction m generalizing s with
  | zero =>
    rw [iterate,step]
    cases hz : todo s with
    | nil => exact ⟨s,rfl,h,hz⟩
    | cons a z => have := h.progress_lt hb hl hz; omega
  | succ m ih =>
    rw [iterate,step]
    cases hz : todo s with
    | nil => exact ⟨s,rfl,h,hz⟩
    | cons a z =>
      obtain ⟨hh,hp⟩ := h.one g hl hz
      exact ih _ hh (by omega)

theorem solved (hb : Budget x V t B) :
    let s := solve (x,B,l,t)
    Ok x V E l t s ∧ todo s = [] := by
  obtain ⟨s,hs,h,hz⟩ := complete g hl hb (2*((height x+2)*(B+2*l.length))+(height x+2)*l.length) _ (init_ok _ _ _ _ _)
    (by unfold fuel; omega)
  simp only [solve,fuel,hs,Sum.elim]
  exact ⟨h,hz⟩

end WM.Route
