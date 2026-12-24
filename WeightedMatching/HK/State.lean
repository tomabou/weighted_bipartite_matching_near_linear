import WeightedMatching.HK.Trail

namespace WM.HK
open Machine
variable {W : Type}

structure Walking (G : Instance W) (s : RAM W) (m : Mode) (M : Edges W)
    (u : ℕ) (p : Stack W) : Prop where
  trail : Trail G M s m u p
  marked : m.1 → label s u = 1
  openRows : m.1 → ∀ i < G.l, 0 < label s i → rest s i ≠ [] →
    i = u ∨ i ∈ p.map parent

/-- At a change of root the stack is empty. There is no active root
when the work list is empty. -/
def Tracking (G : Instance W) (s : RAM W) (m : Mode) (M : Edges W)
    (us : List ℕ) (p : Stack W) : Prop :=
  match us with
  | [] => p = []
  | u::_ => Walking G s m M u p

structure Live (G : Instance W) (m : Mode) (c : Control W) (s : RAM W) (M : Edges W) : Prop where
  good : Ready G s m M
  free : Free G M (c.1 ++ c.2.1)
  failed : ∀ i ∈ c.2.1, m.1 = false ∧ label s i = m.2
  track : Tracking G s m M c.1 c.2.2

def Phase (G : Instance W) (m : Mode) (c : Control W) (s : RAM W) :=
  ∃ M, Live G m c s M

structure Allowed (m : Mode) : Prop where
  finalCap : m.1 → m.2 = 1

/-- On the second pass an exhausted root gives an infeasibility proof. -/
def Ended (G : Instance W) (m : Mode) (us : List ℕ) (s : RAM W) :=
  (∃ M, Ready G s m M ∧ Free G M us ∧
    ∀ i ∈ us, m.1 = false ∧ label s i = m.2) ∨
  (m.1 = true ∧ us ≠ [] ∧ ¬ ∃ X, Perfect G X)

variable {G : Instance W} {s : RAM W} {m : Mode} {M : Edges W}
variable {u v : ℕ} {p : Stack W} {e a : Edge W} {r : Edges W}

theorem Walking.stuck (h : Walking G s m M u []) (hm : m.1) (hr : rest s u = [])
    (hl : Labels G s m) : ∀ e ∈ G.edges, label s (src e) ≤ rank s (dst e) := by
  intro e he
  by_contra! hn
  have hx := hl.active _ he hn
  have hne : rest s (src e) ≠ [] := List.ne_nil_of_mem hx
  have h' := h.openRows hm _ (G.bounds _ he).1 (by omega) hne
  have heq : src e = u := by simpa using h'
  exact hne (heq ▸ hr)

theorem Walking.cut (h : Walking G s m M u p) : Walking G (HK.cut s u) m M u p := by
  refine ⟨h.trail.cut,fun hh => label_cut.trans (h.marked hh),?_⟩
  intro hm i hi hl hr
  by_cases he : i = u
  · exact Or.inl he
  · rw [label_cut] at hl
    simp only [HK.cut,rest_node,if_neg he] at hr
    exact h.openRows hm i hi hl hr

theorem Walking.push (h : Walking G s m M (src e) p) (hs : Stored G s M)
    (ha : a ∈ M) (hd : dst a = dst e) (hl : label s (src a) < label s (src e))
    (he : label s (src e) ≤ label s (src a)+1) :
    Walking G (enter m (occupy (HK.cut s (src e)) e) (src a)) m
      (e::removeAt M (dst e)) (src a) ((e,a)::p) := by
  refine ⟨h.trail.push hs ha hd hl h.marked he,?_,?_⟩
  · intro hm
    simp [enter,hm,mark]
  · intro hm i hi hi' hr
    by_cases hn : i = src a
    · exact Or.inl hn
    · simp only [enter,if_pos hm,mark,label_node,rest_node,if_neg hn,label_occupy,
        rest_occupy] at hi' hr
      exact Or.inr (List.mem_cons.mpr (h.cut.openRows hm i hi hi' hr))

theorem Walking.pop (h : Walking G s m M (src a) ((e,a)::p)) (hu : src a ∉ M.map src)
    (hr : rest s (src a) = []) :
    Walking G (occupy (retreat m s (src a)) a) m (a::removeAt M (dst a)) (src e) p := by
  obtain ⟨_,ht,_,he,hd,hh,hf⟩ := h.trail.top
  refine ⟨ht.pop hu he hd hf,?_,?_⟩
  · intro hm
    simpa only [retreat,if_pos hm,label_occupy] using (hh.trans (if_pos hm))
  · intro hm i hi hl hn
    simp only [retreat,if_pos hm,label_occupy,rest_occupy] at hl hn
    have hne : i ≠ src a := fun heq => hn (heq ▸ hr)
    exact List.mem_cons.mp ((h.openRows hm i hi hl hn).resolve_left hne)

end WM.HK
