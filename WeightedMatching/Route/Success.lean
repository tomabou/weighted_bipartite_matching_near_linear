import WeightedMatching.Route.Search

namespace WM.Route
open Machine Trie
variable {x : Settings} {V : Verts} {E : Edges} {l z : Source} {t : Slots} {s : State}
  {i v : ℕ} {a : Token} {j : ℕ} {b : List ℕ}

theorem Ok.tail (h : Ok x V E l t s) (hz : todo s = a::z) :
    (a :: (z ++ (lost s ++ (sent s).map startOf))).Perm l := by
  have := h.supply; rw [hz] at this; exact this

theorem Ok.cursor (h : Ok x V E l t s) (hl : ∀ a ∈ l, a.1 ∈ V)
    (g : Layout x V E) (hz : todo s = a::z) (hi : i = active a.1 (stack s)) :
    a.1 ∈ V ∧ i ∈ V ∧ Stack x E (rows s) (flow s) a.1 (stack s) i := by
  have hm := hl a ((h.tail hz).mem_iff.mp List.mem_cons_self)
  subst i
  exact ⟨hm,(h.path _ _ hz).vertex g hm,h.path _ _ hz⟩

theorem Ok.failed (h : Ok x V E l t s)
    (hz : todo s = a::z) (hf : height x+1 ≤ ht x (rows s) a.1) :
    Ok x V E l t (fail s a) := by
  refine ⟨h.valid,?_,h.demand,h.actions,h.fresh,?_,fun _ _ _ => Stack.empty,h.raised,h.recorded⟩
  · change ((todo s).tail ++ (a :: (lost s ++ (sent s).map startOf))).Perm l
    rw [hz,List.tail_cons]
    exact List.perm_middle.trans (h.tail hz)
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hf
    · exact h.missed _ hq

variable (g : Layout x V E)
include g

theorem slots_after (a : Token) (s : State) (j : ℕ) (hi : i ∈ V) (hv : v ∈ V) :
    slots x (room (success x s a i j)) v =
      if v = i then (slots x (room s) i).tail else slots x (room s) v :=
  at_put _ _ _ (g.vertex _ hi) (g.vertex _ hv)

theorem Ok.accept (h : Ok x V E l t s) (hl : ∀ a ∈ l, a.1 ∈ V)
    (hz : todo s = a::z) (hi : i = active a.1 (stack s)) (hs : slots x (room s) i = j::b)
    (hh : ht x (rows s) a.1 ≤ height x) :
    Ok x V E l t (success x s a i j) := by
  obtain ⟨ha,hv,hp⟩ := h.cursor hl g hz hi
  have hlen : (stack s).length ≤ height x := by
    have he := hp.order.1
    omega
  refine ⟨h.valid.after g hp.aug hp.desc,?_,?_,.add h.actions ha hv hp.walk hp.aug hlen,
    ?_,h.missed,fun _ _ _ => Stack.empty,h.raised,h.recorded⟩
  · change ((todo s).tail ++ (lost s ++ a :: (sent s).map startOf)).Perm l
    rw [hz,List.tail_cons,← List.append_assoc]
    apply List.perm_middle.trans
    rw [List.append_assoc]; exact h.tail hz
  · intro v hv'
    rw [slots_after g a s j hv hv',h.demand v hv']
    by_cases e : v = i
    · subst v
      simp [sent,success,used,endOf,hs]
    · have hx := Ne.symm e
      simp [sent,success,used,endOf,hx,e]
  · intro v hv' h'
    rw [slots_after g a s j hv hv'] at h'
    apply h.fresh _ hv'
    split at h'
    · subst v; rw [hs]; simp
    · exact h'

end WM.Route
