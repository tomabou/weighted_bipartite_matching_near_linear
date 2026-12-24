import WeightedMatching.Independence.Cells

namespace WM.HK
open Machine Machine.Code

variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {G : Instance W} {s t : RAM W} {M : Edges W} {m : Mode} {c : Control W}

theorem Agree.back (h : Agree G s t) (m : Mode) (a : Active W) :
    P.back.time (m,a) s=P.back.time (m,a) t ∧
    Coordinated (Agree G) (HK.back m a s) (HK.back m a t) := by
  constructor
  · unfold P.back P.backEmpty P.todo P.pop P.retreat P.occupy P.raise P.set P.get
    cell_time
  · unfold HK.back
    cases a.2.2.2.head? with
    | none =>
      simp only [Option.elim]
      split
      · exact ⟨rfl,h⟩
      · exact ⟨rfl,h.raise _⟩
    | some f => exact ⟨rfl,(h.retreat _ _).occupy _⟩

theorem Agree.explore (h : Agree G s t) (x : Config) (a : Active W) (ha : a.1<G.l)
    (hs : Stored G s M) (e : Edge W) (he : e ∈ G.edges) :
    P.explore.time (x,a,e) s=P.explore.time (x,a,e) t ∧
    Coordinated (Agree G) (HK.explore x a e s) (HK.explore x a e t) := by
  have h₁ := h.left _ ha
  have h₂ := h.right _ (G.bounds _ he).2
  unfold P.explore P.mate
  simp only [HK.explore,label,dst] at h₂ ⊢
  cell_time
  simp only [← h₂,← h₁]
  cases hn : s.2 e.2.2.1 with
  | none =>
    simp only [Option.elim]
    constructor
    · unfold P.exploreFree P.skip P.success P.cut P.get P.set P.occupy
      cell_time
      simp only [h₁,P.restart_eq x a.2.1 (HK.occupy (HK.cut s a.1) e) (HK.occupy (HK.cut t a.1) e)]
    · split
      · exact ⟨rfl,h.cut _⟩
      · exact ⟨rfl,((h.cut _).occupy _).restart _ _ _⟩
  | some f =>
    have hm := ((hs.atRight _ (G.bounds _ he).2 f).mp hn).1
    have hf := h.left _ (G.bounds _ (hs.valid.sub hm)).1
    simp only [Option.elim]
    constructor
    · unfold P.exploreTaken P.skip P.push P.enter P.mark P.cut P.get P.set P.occupy
      cell_time
      unfold src at hf
      simp only [h₁,hf]
    · simp only [← hf]
      split
      · exact ⟨rfl,h.cut _⟩
      · exact ⟨rfl,((h.cut _).occupy _).enter _ _⟩

theorem Agree.visit (h : Agree G s t) (x : Config) (a : Active W) (ha : a.1<G.l)
    (hs : Stored G s M) (hr : Rows G s) :
    P.visit.time (x,a) s=P.visit.time (x,a) t ∧
    Coordinated (Agree G) (HK.visit x a s) (HK.visit x a t) := by
  unfold P.visit P.get HK.visit label rest
  cell_time
  simp only [← h.left _ ha]
  split
  · exact ⟨rfl,rfl,h⟩
  · cases hu : (s.1 a.1).2.1.head? with
    | none =>
      have hg := h.back x.1 a
      exact ⟨by simp only [Option.elim,hg.1],hg.2⟩
    | some e =>
      have he : e ∈ rest s a.1 := List.mem_of_mem_head? (by exact hu)
      have hg := h.explore x a ha hs e (hr.sound _ ha _ he).1
      exact ⟨by simp only [Option.elim,hg.1],hg.2⟩

theorem Agree.tick (h : Agree G s t) (hp : Phase G m c s) :
    P.tick.time (config G m,c) s=P.tick.time (config G m,c) t ∧
    Coordinated (Agree G) (HK.tick (config G m) c s) (HK.tick (config G m) c t) := by
  obtain ⟨us,fs,p⟩ := c
  unfold P.tick
  cell_time
  cases us with
  | nil => simp only [HK.tick,List.head?_nil,Option.elim]; exact ⟨trivial,rfl,h⟩
  | cons u us =>
    obtain ⟨M,hl⟩ := hp
    have hv := h.visit (config G m) (u,us,fs,p) hl.source.1 hl.good.stored hl.good.rows
    exact ⟨by simp only [List.head?_cons,List.tail_cons,Option.elim,hv.1],hv.2⟩

theorem Agree.search (h : Agree G s t) (hm : Allowed m) (hp : Phase G m c s) (n : ℕ) :
    P.search.time (config G m,n,c) s=P.search.time (config G m,n,c) t ∧
    Coordinated (Agree G) (HK.search (config G m) n c s) (HK.search (config G m) n c t) := by
  unfold P.search
  apply Cmd.loop_eq _ _ _ _ (Agree G) (Phase G m) h hp
  intro d u v h' hp'
  obtain ⟨ht,hc⟩ := h'.tick hp'
  refine ⟨?_,hc,?_⟩
  · unfold P.body
    rw [Cmd.time_onInput,Cmd.time_onInput,ht]
  · intro b he
    change (HK.tick (config G m) d u).1=.inl b at he
    have hv := tick_ok hm hp'
    rw [Transition,he] at hv
    exact hv.1

end WM.HK
