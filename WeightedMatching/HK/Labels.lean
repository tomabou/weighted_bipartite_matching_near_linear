import WeightedMatching.HK.Swap

namespace WM.HK
open Machine
variable {W : Type} {G : Instance W} {s : RAM W} {m : Mode}
variable {i j u v : ℕ} {e a : Edge W} {r : Edges W}

theorem Rows.node (h : Rows G s) (u k : ℕ) {r : Edges W}
    (hr : ∀ e ∈ r, e ∈ G.edges ∧ src e = u) (hl : r.length ≤ (row s u).length) :
    Rows G (HK.node s u k r) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [row_node] using h.present
  · intro v hv
    rw [rest_node]
    split
    · rename_i he; subst v; exact hr
    · exact h.sound v hv
  · simpa only [row_node] using h.all
  · intro v hv
    rw [rest_node,row_node]
    split
    · rename_i he; subst v; exact hl
    · exact h.small _ hv
  · simpa only [row_node] using h.sum

theorem Rows.occupy (h : Rows G s) (a : Edge W) : Rows G (HK.occupy s a) :=
  ⟨h.present,h.sound,h.all,h.small,h.sum⟩

theorem Rows.cut (h : Rows G s) (hu : u < G.l) : Rows G (HK.cut s u) :=
  h.node u _ (fun e he => h.sound _ hu _ (List.mem_of_mem_tail he))
    (by rw [List.length_tail]; exact (Nat.sub_le _ _).trans (h.small _ hu))

theorem Rows.enter (h : Rows G s) (hu : u < G.l) :
    Rows G (HK.enter m s u) := by
  rw [HK.enter]
  split
  · exact h.node u _ (h.sound u hu) (h.small u hu)
  · exact h

theorem Rows.retreat (h : Rows G s) (hu : u < G.l) :
    Rows G (HK.retreat m s u) := by
  rw [HK.retreat]
  split
  · exact h
  · exact h.node u _ (h.all u hu) le_rfl

theorem Labels.occupy (h : Labels G s m) (he : rank s (dst e) ≤ label s (src e)) :
    Labels G (HK.occupy s e) m := by
  have mon (v : ℕ) : rank s v ≤ rank (HK.occupy s e) v := by
    rw [rank_occupy]
    split
    · subst v; exact he
    · exact le_rfl
  exact ⟨h.bound, fun _ ha => (h.slope _ ha).trans (Nat.succ_le_succ (mon _)),
    fun _ ha hx => h.active _ ha (lt_of_le_of_lt (mon _) hx),h.virgin⟩

/-- After the row cursor moves past e, the corresponding right endpoint
must have reached at least e's left label. -/
theorem Labels.drop (h : Labels G s m) (hr : rest s (src e) = e::r)
    (hv : m.1 → label s (src e) = 1)
    {t : RAM W} (ht : t.1 = (cut s (src e)).1)
    (mon : ∀ v, rank s v ≤ rank t v) (high : label s (src e) ≤ rank t (dst e)) :
    Labels G t m := by
  have hl (u : ℕ) : label t u = label s u :=
    (congrArg (fun b : Buffer (Node W) => (b u).1) ht).trans label_cut
  have hc (u : ℕ) : rest t u = if u = src e then r else rest s u := by
    rw [show rest t u = rest (cut s (src e)) u from
      congrArg (fun b : Buffer (Node W) => (b u).2.1) ht]
    simp only [cut,rest_node,hr,List.tail_cons]
  have ha (u : ℕ) : row t u = row s u :=
    (congrArg (fun b : Buffer (Node W) => (b u).2.2) ht).trans row_node
  refine ⟨fun u hu => (hl u).trans_le (h.bound u hu),?_,?_,?_⟩
  · intro a he
    rw [hl]
    exact (h.slope _ he).trans (Nat.succ_le_succ (mon _))
  · intro a he hne
    rw [hl] at hne
    have hb := h.active _ he (lt_of_le_of_lt (mon _) hne)
    rw [hc]
    split
    · rename_i hs
      rw [hs,hr,List.mem_cons] at hb
      exact hb.resolve_left (by rintro rfl; omega)
    · exact hb
  · intro hm u hu hz
    rw [hl] at hz
    have hn : u ≠ src e := by rintro rfl; have := hv hm; omega
    rw [hc,if_neg hn,ha]
    exact h.virgin hm _ hu hz

theorem Labels.skip (h : Labels G s m) (hr : rest s (src e) = e::r)
    (hv : m.1 → label s (src e) = 1)
    (hn : label s (src e) ≤ rank s (dst e)) : Labels G (cut s (src e)) m :=
  h.drop hr hv rfl (fun _ => rank_cut.ge) (hn.trans_eq rank_cut.symm)

theorem Labels.follow (h : Labels G s m) (hr : rest s (src e) = e::r)
    (hv : m.1 → label s (src e) = 1)
    (hn : rank s (dst e) < label s (src e)) :
    Labels G (HK.occupy (cut s (src e)) e) m := by
  apply h.drop hr hv (t := HK.occupy (cut s (src e)) e) rfl
  · intro v
    rw [rank_occupy,label_cut,rank_cut]
    split
    · subst v; exact hn.le
    · exact le_rfl
  · simp

theorem Labels.enter (h : Labels G s m) (hr : Rows G s) (hu : u < G.l)
    (hm : m.1 → m.2 = 1) (hz : m.1 → label s u = 0) :
    Labels G (HK.enter m s u) m := by
  rw [HK.enter]
  split
  · rename_i hmode
    have h0 := hz hmode
    have mon (v : ℕ) : rank s v ≤ rank (mark s u) v := rank_node_mono (by omega)
    refine ⟨?_,?_,?_,?_⟩
    · intro v hv
      simp only [mark,label_node]
      split
      · exact (hm hmode).ge
      · exact h.bound _ hv
    · intro e he
      rw [mark,label_node]
      split
      · omega
      · exact (h.slope _ he).trans (Nat.succ_le_succ (mon _))
    · intro e he hx
      simp only [mark,label_node,rest_node] at hx ⊢
      split at hx
      · rename_i h'
        rw [if_pos h',h.virgin hmode _ hu h0,← h']
        exact hr.present e he
      · rename_i h'
        rw [if_neg h']
        exact h.active e he (lt_of_le_of_lt (mon _) hx)
    · intro _ v hv hx
      simp only [mark,label_node,rest_node,row_node] at hx ⊢
      split at hx
      · contradiction
      · rename_i h'
        rw [if_neg h']
        exact h.virgin hmode _ hv hx
  · exact h

theorem Labels.retreat (h : Labels G s m) (hr : Rows G s)
    (h0 : rest s u = []) (hl : m.1 = false → label s u < m.2) :
    Labels G (HK.retreat m s u) m := by
  rw [HK.retreat]
  split
  · exact h
  · rename_i hmode
    have mon (v : ℕ) : rank s v ≤ rank (raise s u) v := rank_node_mono (Nat.le_succ _)
    refine ⟨?_,?_,?_,fun h' => (hmode h').elim⟩
    · intro v hv
      simp only [raise,label_node]
      split
      · exact hl (by simpa using hmode)
      · exact h.bound _ hv
    · intro e he
      rw [raise,label_node]
      split
      · rename_i hs
        apply Nat.succ_le_succ
        apply le_trans _ (mon _)
        by_contra! hn
        have hx := h.active e he (hs.symm ▸ hn)
        rw [hs,h0] at hx
        contradiction
      · exact (h.slope _ he).trans (Nat.succ_le_succ (mon _))
    · intro e he hx
      simp only [raise,label_node,rest_node] at hx ⊢
      split at hx
      · rename_i hs
        rw [if_pos hs,← hs]
        exact hr.present _ he
      · rename_i hs
        rw [if_neg hs]
        exact h.active _ he (lt_of_le_of_lt (mon _) hx)

end WM.HK
