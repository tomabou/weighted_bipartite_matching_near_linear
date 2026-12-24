import WeightedMatching.Route.Break

namespace WM.Route
open Machine Trie

structure Decomposition (E : Edges) (l t : Source) (u : Path) (y : List Shipment) : Prop where
  src : (y.map startOf).Perm l
  dst : (y.map endOf).Perm t
  walks : ∀ a ∈ y, Walk E (startOf a).1 (steps a) (endOf a).1
  load : ∀ e, crossing (joined y) e ≤ crossing u e
  length : mass y ≤ u.length

namespace Break
variable {n v : ℕ} {E : Edges} {l t r w : Source} {u q : Path} {s : State} {a b : Token}
  {d : Dart}

theorem Inv.sent (h : Inv n E l t u s r q) (g : Input n E l t u)
    (hs : supply s = a::w) (hv : active a.1 (path s) = v)
    (hb : bucket n (sinks s) v = b::r') :
    ∃ r'', Inv n E l t u (send n s a v b) r'' q := by
  obtain ⟨hw,hi⟩ := h.current _ _ hs
  rw [hv] at hw hi
  obtain ⟨hk,r'',hp,hh⟩ := h.b.take hi hb
  refine ⟨r'',h.a,hh,?_,?_,?_,?_,?_⟩
  · have := h.src
    rw [hs,List.cons_append] at this
    unfold supply at hs
    simpa only [supply,out,send,hs,List.tail_cons,List.map_cons,startOf] using
      (List.perm_middle (l₁ := w)).trans this
  · exact List.perm_middle.trans ((hp.symm.append_right _).trans h.dst)
  · simpa [send,arcs,path,out,joined,steps] using h.all
  · intro c y he
    change (supply s).tail = _ at he
    rw [hs,List.tail_cons] at he
    exact ⟨.nil,g.bounded _ (h.src.mem_iff.mp (by simp [hs,he]))⟩
  · intro c hc
    change c ∈ (a,b,path s)::out s at hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact hk.symm ▸ hw
    · exact h.walks _ hc

theorem Inv.pushed (h : Inv n E l t u s r q) (g : Input n E l t u)
    (hs : supply s = a::w) (hv : active a.1 (path s) = v)
    (ha : bucket n (arcs s) v = d::p) :
    ∃ q', Inv n E l t u (push n s v d) r q' ∧ q.length = q'.length+1 := by
  obtain ⟨hw,hi⟩ := h.current _ _ hs
  rw [hv] at hw hi
  obtain ⟨hk,q',hp,hh⟩ := h.a.take hi ha
  have hd : d ∈ u := h.all.mem_iff.mp (List.mem_append_left _ (hp.mem_iff.mpr List.mem_cons_self))
  refine ⟨q',⟨hh,h.b,h.src,h.dst,?_,?_,h.walks⟩,hp.length_eq⟩
  · exact List.perm_middle.trans ((hp.symm.append_right _).trans h.all)
  · intro c y he
    change supply s = _ at he
    rw [hs] at he
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    rw [← hk] at hw
    exact ⟨hw.step (g.inside _ hd),g.heads _ hd⟩

theorem Inv.finished (h : Inv n E l t u s r q) (g : Input n E l t u) (hs : supply s = []) :
    Decomposition E l t u (out s) := by
  have hl := h.src.length_eq
  have ht := h.dst.length_eq
  simp only [hs,List.length_append,List.length_map,List.length_nil] at hl ht
  have hr : r = [] := List.eq_nil_of_length_eq_zero (by have := g.equal; omega)
  refine ⟨by simpa [hs] using h.src,by simpa [hr] using h.dst,h.walks,?_,?_⟩
  · intro e
    rw [← crossing_perm h.all,crossing_append,crossing_append]
    omega
  · have := h.all.length_eq
    simp only [List.length_append,joined_length] at this
    omega

theorem Inv.finish (g : Input n E l t u) (k : ℕ) (s : State) (h : Inv n E l t u s r q)
    (hbound : supply s = [] ∨ (supply s).length + q.length ≤ k) :
    Decomposition E l t u (out ((go n)^[k] s)) := by
  induction k generalizing s r q with
  | zero =>
    apply h.finished g
    exact hbound.elim id fun he => List.eq_nil_of_length_eq_zero (by omega)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases hs : supply s with
    | nil =>
      rw [show go n s = s by simp [go,hs]]
      exact ih _ h (.inl hs)
    | cons a w =>
      simp only [hs,List.length_cons,List.cons_ne_nil,false_or] at hbound
      let v := active a.1 (path s)
      rw [go,hs,List.head?_cons,Option.elim_some,proceed]
      change Decomposition E l t u (out ((go n)^[k] (proceed n s a v)))
      unfold proceed
      cases hb : bucket n (sinks s) v with
      | cons b r' =>
        obtain ⟨r'',hh⟩ := h.sent g hs (v := v) rfl hb
        apply ih _ hh
        right
        change (supply s).tail.length+_ ≤ _
        rw [hs,List.tail_cons]
        omega
      | nil =>
        cases ha : bucket n (arcs s) v with
        | nil => exact (h.blocked g hs (v := v) rfl hb ha).elim
        | cons d p =>
          obtain ⟨q',hh,he⟩ := h.pushed g hs (v := v) rfl ha
          apply ih _ hh
          right
          change (supply s).length+_ ≤ _
          rw [hs,List.length_cons]
          omega

theorem correct (h : Input n E l t u) : Decomposition E l t u (solve (n,l,t,u)) :=
  Inv.finish h _ _ (initial h) (.inr le_rfl)

end Break

def decompose (x : Settings) (f : Flow) (l : List Shipment) :=
  Break.solve (bits x,l.map startOf,l.map endOf,enumerate x f l)

structure Paired (x : Settings) (E : Edges) (l y : List Shipment) : Prop where
  src : (y.map startOf).Perm (l.map startOf)
  dst : (y.map endOf).Perm (l.map endOf)
  routes : Routes E y (capacity x)
  total : mass y ≤ height x*l.length

variable {x : Settings} {V : Verts} {E : Edges} {r : Rows} {f : Flow} {l : List Shipment}

theorem LogOf.paired (g : Layout x V E) (h : LogOf x V E f l) (hv : Valid x V E r f) :
    Paired x E l (decompose x f l) := by
  have hi : Break.Input (bits x) E (l.map startOf) (l.map endOf) (enumerate x f l) := by
    refine ⟨?_,?_,fun d hd => g.vertex _ (g.src _ (h.enum_inside g d hd)),
      fun d hd => g.vertex _ (g.dst _ (h.enum_inside g d hd)),h.enum_inside g,by simp,?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact g.vertex _ (h.entries _ hb).1
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact g.vertex _ (h.entries _ hb).2.1
    · intro z; rw [h.enum_test g,h.balance g]
  have hh := Break.correct hi
  exact ⟨hh.src,hh.dst,⟨hh.walks,fun e => (hh.load e).trans (h.enum_load g hv e)⟩,
    hh.length.trans (h.enum_length g)⟩

end WM.Route
