import WeightedMatching.HK.Advance

namespace WM.HK

variable {W : Type} {G : Instance W} {s : RAM W} {m : Mode} {M : Edges W}
variable {u : ℕ} {us fs : List ℕ} {e a : Edge W} {p : Stack W}

theorem Live.keep_failed (h : Live G m (u::us,fs,p) s M) (i : ℕ) (hi : i ∈ fs) :
    m.1 = false ∧ label (retreat m s u) i = m.2 := by
  obtain ⟨h1,h2⟩ := h.failed i hi
  have hh : u ∉ us++fs := (List.nodup_cons.mp h.free.nodup).1
  have hn : i ≠ u := by rintro rfl; exact hh (List.mem_append_right _ hi)
  simp [retreat,raise,h1,hn,h2]

theorem pop_ok (h : Live G m (src a::us,fs,(e,a)::p) s M)
    (hr : rest s (src a) = []) (hl : m.1 = false → label s (src a) < m.2) :
    Transition G m (src a::us,fs,(e,a)::p) s (pop m (src a,us,fs,(e,a)::p) (e,a) s) := by
  obtain ⟨_,_,ha,he,hd,hh,_⟩ := h.walking.trail.top
  have hM : Stored G (retreat m s (src a)) M := by
    rw [retreat]; split
    · exact h.good.stored
    · exact h.good.stored.node _ _ _
  have hu := h.source.1
  have ht := h.good.rows.retreat (m := m) hu
  have hL := h.good.labels.retreat h.good.rows hr hl
  have hk : rank (retreat m s (src a)) (dst a) ≤ label (retreat m s (src a)) (src a) := by
    have hn : src e ≠ src a := fun heq => h.source.2 (List.mem_map.mpr ⟨e,he,heq⟩)
    rw [hd,rank_match (hM.get he),retreat]
    split
    · rename_i h1
      rw [hh,if_pos h1,h.walking.marked h1]
    · rename_i h1
      simp [raise,hn,hh,h1]
  obtain ⟨hn,hf⟩ := hM.swap ha h.free he hd.symm
  have hh' (i : ℕ) (hi : i ∈ fs) := h.keep_failed i hi
  have hw := h.walking.pop h.source.2 hr
  have hc := credit_retreat hu hr hl
  unfold pop
  dsimp only [List.tail_cons]
  refine same_size (M := a::removeAt M (dst a))
    ⟨⟨hn,ht.occupy a,hL.occupy hk⟩,hf,hh',hw⟩ ?_
  rw [credit_occupy,List.length_cons]
  omega

theorem relabel_ok (h : Live G m (u::us,fs,[]) s M) (hr : rest s u = [])
    (hm : m.1 = false) (hl : label s u < m.2) :
    Transition G m (u::us,fs,[]) s (.inl (u::us,fs,[]),raise s u) := by
  have hu := h.source.1
  have hg := h.good.rows.retreat (m := m) hu
  have hL := h.good.labels.retreat h.good.rows hr (fun _ => hl)
  have hh := h.keep_failed
  simp only [retreat,hm,Bool.false_eq_true,if_false] at hg hL hh
  have hw : Walking G (raise s u) m M u [] :=
    ⟨.nil _,fun h => by simp [hm] at h,fun h => by simp [hm] at h⟩
  refine same_size (M := M) ⟨⟨h.good.stored.node _ _ _,hg,hL⟩,h.free,
    fun i hi => ⟨hm,(hh i hi).2⟩,hw⟩ ?_
  have hc := credit_raise hu hr hl
  omega

theorem back_ok (h : Live G m (u::us,fs,p) s M)
    (hr : rest s u = []) (hl : m.1 = false → label s u < m.2) :
    Transition G m (u::us,fs,p) s (back m (u,us,fs,p) s) := by
  cases p with
  | nil =>
    simp only [back,List.head?_nil,Option.elim]
    split
    · rename_i hm
      have hg := h.walking.stuck hm hr h.good.labels
      have hn := h.free.stuck h.good.stored (h.walking.marked hm) hg
      exact ended_pay (Or.inr ⟨hm,List.cons_ne_nil _ _,hn⟩) _
    · rename_i hm
      have hm' : m.1 = false := by simpa using hm
      exact relabel_ok h hr hm' (hl hm')
  | cons f p =>
    obtain ⟨e,a⟩ := f
    obtain ⟨rfl,_⟩ := h.walking.trail.top
    exact pop_ok h hr hl

theorem defer_ok (h : Live G m (u::us,fs,p) s M) (hm : m.1 = false)
    (hl : m.2 ≤ label s u) :
    Transition G m (u::us,fs,p) s (.inl (us,u::fs,[]),s) := by
  have he := le_antisymm (h.good.labels.bound _ h.source.1) hl
  have hf : Free G M (us++u::fs) := by
    have hp : (u::(us++fs)).Perm (us++u::fs) := List.perm_middle.symm
    exact ⟨h.free.nodup.perm hp,fun _ hi => h.free.space _ (hp.mem_iff.mpr hi),
      by rw [← hp.length_eq]; exact h.free.count⟩
  have hw : Tracking G s m M us [] := by
    cases us with
    | nil => rfl
    | cons v us =>
      exact (show Walking G s m M v [] from
        ⟨.nil _,fun h => by simp [hm] at h,fun h => by simp [hm] at h⟩)
  have hh : ∀ i ∈ u::fs, m.1 = false ∧ label s i = m.2 := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨hm,he⟩
    · exact h.failed i hi
  refine (show Phase G m _ _ ∧ _ from ⟨⟨M,h.good,hf,hh,hw⟩,?_⟩)
  simp [potential,fee,weight,hm]
  omega

theorem tick_ok (hm : Allowed m) {c : Control W} (hc : Phase G m c s) :
    Transition G m c s (tick (config G m) c s) := by
  obtain ⟨us,fs,p⟩ := c
  obtain ⟨M,h⟩ := hc
  cases us with
  | nil =>
    have hh : Ended G m fs s := Or.inl ⟨M,h.good,h.free,h.failed⟩
    exact ended_pay hh _
  | cons u us =>
    simp only [tick,List.head?_cons,Option.elim,List.tail_cons,visit,config,Bool.and_eq_true,
      Bool.not_eq_true',decide_eq_true_eq]
    split
    · rename_i hh
      exact defer_ok h hh.1 hh.2
    · rename_i hh
      have hl : m.1 = false → label s u < m.2 := fun he =>
        lt_of_not_ge (fun hn => hh ⟨he,hn⟩)
      cases hr : rest s u with
      | nil => exact back_ok h hr hl
      | cons e r => exact explore_ok hm h hr

end WM.HK
