import WeightedMatching.Route.Success

namespace WM.Route
open Machine Trie
variable {x : Settings} {V : Verts} {E : Edges} {l z : Source} {t : Slots} {s : State}
  {i v : ℕ} {a : Token} {d : Dart} {p : Path}

theorem Ok.on_path {r : Rows} {f : Flow} {q : Path} (hz : todo s = a::z)
    (hp : Stack x E r f a.1 q (active a.1 q)) :
    ∀ b w, todo s = b::w → Stack x E r f b.1 q (active b.1 q) := by
  intro b w hb
  have he := (List.cons.inj (hz.symm.trans hb)).1
  subst b; exact hp

variable (g : Layout x V E) (hl : ∀ a ∈ l, a.1 ∈ V)
include g hl

theorem Ok.advance (h : Ok x V E l t s) (hz : todo s = a::z)
    (hi : i = active a.1 (stack s)) (hr : left x (rows s) i = d::p)
    (he : enter x (rows s) (flow s) i d) : Ok x V E l t (push s d) := by
  obtain ⟨_,hv,hp⟩ := h.cursor hl g hz hi
  simp only [enter,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,not_le] at he
  have hm : d ∈ left x (rows s) i := by rw [hr]; exact List.mem_cons_self
  obtain ⟨hd,ht⟩ := g.incident i hv d ((h.valid.rowOK _ hv).subset hm) he.1.1
  have hh := (h.valid.labels d hd he.1.2).1
  have hu : Descent x (rows s) d := by
    rw [Descent,ht]; rw [ht] at hh; omega
  exact ⟨h.valid,h.supply,h.demand,h.actions,h.fresh,h.missed,
    Ok.on_path hz (hp.push hd ht hu he.1.2),h.raised,h.recorded⟩

theorem Ok.ignore (h : Ok x V E l t s) (hz : todo s = a::z)
    (hi : i = active a.1 (stack s)) (hr : left x (rows s) i = d::p)
    (he : ¬enter x (rows s) (flow s) i d) (hs : slots x (room s) i = []) :
    Ok x V E l t (discard x s i) := by
  obtain ⟨_,hv,hp⟩ := h.cursor hl g hz hi
  have hp' := hp.skip g hv
  have hq : Stack x E (skip x (rows s) i) (flow s) a.1 (stack s) (active a.1 (stack s)) :=
    hi ▸ hp'
  refine ⟨h.valid.skipped g hv hr he,h.supply,h.demand,h.actions,?_,?_,Ok.on_path hz hq,?_,?_⟩
  · intro v hw hh
    have hn : v ≠ i := fun he => hh (he.symm ▸ hs)
    rw [show rows (discard x s i) = skip x (rows s) i from rfl,cell_skip g _ hv hw,if_neg hn]
    exact h.fresh _ hw hh
  · intro b hb
    have hm := hl b (h.supply.mem_iff.mp (List.mem_append.mpr
      (.inr (List.mem_append.mpr (.inl hb)))))
    exact (h.missed b hb).trans_eq (ht_skip g _ hv hm).symm
  · intro v hw hh
    exact h.raised v hw (hh.trans_eq (ht_skip g _ hv hw))
  · intro v hw
    obtain ⟨h₁,h₂⟩ := h.recorded v hw
    exact ⟨h₁,h₂.trans_eq (ht_skip g _ hv h₁).symm⟩

theorem Ok.lifted (h : Ok x V E l t s) (hz : todo s = a::z)
    (hi : i = active a.1 (stack s)) (hr : left x (rows s) i = [])
    (hh : ht x (rows s) a.1 ≤ height x) (hs : slots x (room s) i = []) :
    Ok x V E l t (climb x s i) := by
  obtain ⟨_,hv,hp⟩ := h.cursor hl g hz hi
  have ha : ht x (rows s) i ≤ height x := by have := hp.order.1; omega
  have hb : ∀ v ∈ V, ht x (rows s) v ≤ ht x (raise x (rows s) i) v := by
    intro v hw
    rw [ht_raise g _ hv hw]
    split
    · subst v; omega
    · exact le_rfl
  refine ⟨h.valid.raised g hv hr ha,h.supply,h.demand,h.actions,?_,?_,Ok.on_path hz ?_,?_,?_⟩
  · intro v hw hh'
    have hn : v ≠ i := fun he => hh' (he.symm ▸ hs)
    rw [show rows (climb x s i) = raise x (rows s) i from rfl,cell_raise g _ hv hw,if_neg hn]
    exact h.fresh _ hw hh'
  · intro b hc
    have hm := hl b (h.supply.mem_iff.mp (List.mem_append.mpr
      (.inr (List.mem_append.mpr (.inl hc)))))
    exact (h.missed b hc).trans_le (hb _ hm)
  · change Stack x E (raise x (rows s) i) (flow s) a.1 (stack s).tail (active a.1 (stack s).tail)
    cases he : stack s with
    | nil => exact Stack.empty
    | cons d p =>
      rw [he] at hp
      have hh' := (hp.retreat g).2
      rw [List.tail_cons,hh'.walk.last]
      exact hh'
  · intro v hw ht'
    by_cases hn : v = i
    · exact List.mem_cons.mpr (.inl hn)
    · exact List.mem_cons_of_mem _ (h.raised v hw
        (ht'.trans_eq ((ht_raise g _ hv hw).trans (if_neg hn))))
  · intro v hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact ⟨hv,by change 0 < ht x (raise x (rows s) v) v; rw [ht_raise g _ hv hv,if_pos rfl]; omega⟩
    · obtain ⟨h₁,h₂⟩ := h.recorded v hw
      exact ⟨h₁,h₂.trans_le (hb _ h₁)⟩

end WM.Route
