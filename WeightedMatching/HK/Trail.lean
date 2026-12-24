import WeightedMatching.HK.Gap

/-! The stack represents swaps that can still be undone. The previous
matching need not be copied or restored from a stored snapshot. -/
namespace WM.HK

variable {W : Type}

def parent (a : Frame W) := src a.1

inductive Trail (G : Instance W) (M : Edges W) (s : RAM W) (m : Mode) :
    ℕ → Stack W → Prop where
  | nil (u : ℕ) : Trail G M s m u []
  | step {e a : Edge W} {p : Stack W}
      (tail : Trail G M s m (src e) p) (old : a ∈ G.edges) (current : e ∈ M)
      (same : dst a = dst e)
      (high : label s (src e) = if m.1 then 1 else label s (src a)+1)
      (fresh : ∀ f ∈ p, dst f.1 ≠ dst e) : Trail G M s m (src a) ((e,a)::p)

variable {G : Instance W} {M N : Edges W} {s t : RAM W} {m : Mode}
variable {u v : ℕ} {e a : Edge W} {p : Stack W}

theorem Trail.current (h : Trail G M s m u p) : ∀ f ∈ p, f.1 ∈ M := by
  induction h with
  | nil => simp
  | step _ _ he _ _ _ ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact he
    · exact ih f hf

theorem Trail.monotone (h : Trail G M s m u p) (hm : m.1 → label s u = 1) :
    ∀ f ∈ p, label s u ≤ label s (parent f) := by
  induction h with
  | nil => simp
  | @step e a p h _ _ _ hh _ ih =>
    have he : label s (src a) ≤ label s (src e) := by
      rw [hh]; split
      · exact (hm (by assumption)).le
      · omega
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact he
    · exact he.trans (ih (fun h => by simpa [h] using hh) f hf)

theorem Trail.transfer (h : Trail G M s m u p)
    (hc : ∀ f ∈ p, f.1 ∈ N)
    (hl : ∀ i, i = u ∨ i ∈ p.map parent → label t i = label s i) :
    Trail G N t m u p := by
  induction h with
  | nil => exact .nil _
  | @step e a p h ha _ hd hh hf ih =>
    have he := hl (src e) (Or.inr List.mem_cons_self)
    refine .step (ih ?_ ?_) ha (hc _ List.mem_cons_self) hd ?_ hf
    · exact fun f h => hc _ (List.mem_cons_of_mem _ h)
    · exact fun i hi => hl i (Or.inr (List.mem_cons.mpr hi))
    · rw [he,hl _ (Or.inl rfl),hh]

theorem Trail.cut (h : Trail G M s m u p) :
    Trail G M (HK.cut s v) m u p := h.transfer h.current (fun _ _ => label_cut)

theorem Trail.push (h : Trail G M s m (src e) p) (hs : Stored G s M)
    (ha : a ∈ M) (hd : dst a = dst e)
    (ha' : label s (src a) < label s (src e)) (hv : m.1 → label s (src e) = 1)
    (he' : label s (src e) ≤ label s (src a)+1) :
    Trail G (e::removeAt M (dst e)) (enter m (occupy (HK.cut s (src e)) e) (src a))
      m (src a) ((e,a)::p) := by
  have hh (f : Frame W) (hf : f ∈ p) : label s (src a) < label s (src f.1) :=
    lt_of_lt_of_le ha' (h.monotone hv f hf)
  have hf (f : Frame W) (hfp : f ∈ p) : dst f.1 ≠ dst e := by
    intro hx
    have heq := hs.valid.dst_unique (h.current f hfp) ha (hx.trans hd.symm)
    exact (hh f hfp).ne (congrArg (fun z => label s (src z)) heq.symm)
  have hl (i : ℕ) (hi : label s (src a) < label s i) :
      label (enter m (occupy (HK.cut s (src e)) e) (src a)) i = label s i := by
    have hn : i ≠ src a := by rintro rfl; omega
    unfold enter
    split <;> simp [mark,hn]
  refine .step (h.transfer ?_ ?_) (hs.valid.sub ha) List.mem_cons_self hd ?_ hf
  · exact fun f hfp => List.mem_cons_of_mem _
      (mem_removeAt.mpr ⟨h.current f hfp,hf f hfp⟩)
  · rintro i (rfl | hi)
    · exact hl _ ha'
    · obtain ⟨f,hfp,rfl⟩ := List.mem_map.mp hi
      exact hl _ (hh f hfp)
  · rw [hl _ ha']
    by_cases ht : m.1
    · exact (hv ht).trans (if_pos ht).symm
    · simp only [enter,if_neg ht,label_occupy,label_cut]
      omega

theorem Trail.pop (h : Trail G M s m (src e) p) (hu : src a ∉ M.map src)
    (he : e ∈ M) (hd : dst a = dst e) (hf : ∀ f ∈ p, dst f.1 ≠ dst e) :
    Trail G (a::removeAt M (dst a)) (occupy (retreat m s (src a)) a) m (src e) p := by
  apply h.transfer
  · intro f hfp
    exact List.mem_cons_of_mem _ (mem_removeAt.mpr ⟨h.current f hfp,
      fun h' => hf f hfp (h'.trans hd)⟩)
  · intro i hi
    have hm : i ∈ M.map src := by
      rcases hi with rfl | hi
      · exact src_mem he
      · obtain ⟨f,hfp,rfl⟩ := List.mem_map.mp hi
        exact src_mem (h.current f hfp)
    have hn : i ≠ src a := by rintro rfl; contradiction
    simp only [label_occupy,retreat]
    split <;> simp [raise,hn]

theorem Trail.top {f : Frame W} (h : Trail G M s m u (f::p)) :
    u = src f.2 ∧ Trail G M s m (src f.1) p ∧ f.2 ∈ G.edges ∧ f.1 ∈ M ∧
      dst f.2 = dst f.1 ∧
      label s (src f.1) = (if m.1 then 1 else label s (src f.2)+1) ∧
      ∀ f' ∈ p, dst f'.1 ≠ dst f.1 := by
  cases h with
  | step h a b c d e => exact ⟨rfl,h,a,b,c,d,e⟩

end WM.HK
