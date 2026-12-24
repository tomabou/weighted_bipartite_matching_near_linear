import WeightedMatching.Trie.Group

/-!
Elimination of a unique perfect matching. After taking a leaf we remove
only its column. The row then has degree zero. No graph search or
matching computation is implicit in the extraction algorithm.
-/
namespace WM.Near
abbrev EdgeR := Edge ℝ
abbrev EList := Edges ℝ
abbrev Ends := ℕ × ℕ
def ends (e : EdgeR) : Ends := (src e,dst e)

namespace Peel
noncomputable section

/-- Drop vertices with no predecessor until the restriction is onto. -/
private theorem stable {α : Type} (f : α → α) (l : List α)
    (nonempty : l ≠ []) (closed : ∀ x, x ∈ l → f x ∈ l) :
    ∃ s : List α, s ⊆ l ∧ (∃ x, x ∈ s) ∧ ∀ y, y ∈ s → ∃ x, x ∈ s ∧ f x = y := by
  classical
  suffices ∀ n : ℕ, ∀ r : List α, r.length = n → r ≠ [] →
      (∀ x, x ∈ r → f x ∈ r) →
      ∃ s : List α, s ⊆ r ∧ (∃ x, x ∈ s) ∧ ∀ y, y ∈ s → ∃ x, x ∈ s ∧ f x = y from
    this l.length l rfl nonempty closed
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r hr hne hc
    by_cases h : ∃ y, y ∈ r ∧ ¬ ∃ x, x ∈ r ∧ f x = y
    · obtain ⟨y, hy, no⟩ := h
      have keep : ∀ x, x ∈ r → f x ∈ r.erase y := by
        intro x hx
        have ne : f x ≠ y := fun e => no ⟨x,hx,e⟩
        exact (List.mem_erase_of_ne ne).mpr (hc x hx)
      have lt : (r.erase y).length < n := by
        rw [List.length_erase_of_mem hy]
        have := List.length_pos_of_mem hy
        omega
      obtain ⟨s,hs,hx⟩ := ih _ lt _ rfl (List.ne_nil_of_mem (keep y hy))
        (fun x hx => keep x (List.mem_of_mem_erase hx))
      exact ⟨s,hs.trans List.erase_subset,hx⟩
    · exact ⟨r,List.Subset.refl _,List.exists_mem_of_ne_nil r hne,
        fun y hy => Classical.byContradiction (fun no => h ⟨y,hy,no⟩)⟩

/-- A statement about remaining edges, without renumbering vertices. -/
structure Alone (l m : EList) : Prop extends Matching l m where
  nodupList : l.Nodup
  rows : ∀ e ∈ l, src e ∈ m.map src
  columns : ∀ e ∈ l, dst e ∈ m.map dst
  only : ∀ r, Matching l r → r.length = m.length → r ⊆ m

def single (l : EList) (e : EdgeR) := ∀ a ∈ l, src a = src e → a = e
def dropCol (v : ℕ) (l : EList) := l.filter (fun a => !decide (dst a=v))
def col (v : ℕ) (l : EList) := Trie.segment dst l v
def row (u : ℕ) (l : EList) := Trie.segment src l u

variable {l m : EList} {e : EdgeR} {v u : ℕ}

theorem Alone.leaf (h : Alone l m) (hn : m ≠ []) :
    ∃ e ∈ m, single l e := by
  classical
  by_contra no
  have other : ∀ x : EdgeR, ∃ y z : EdgeR, x ∈ m →
      y ∈ l ∧ src y = src x ∧ y ≠ x ∧ z ∈ m ∧ dst z = dst y := by
    intro x
    by_cases hx : x ∈ m
    · have hx' : ¬single l x := fun hs => no ⟨x,hx,hs⟩
      unfold single at hx'
      push_neg at hx'
      obtain ⟨y,hy,hl,he⟩ := hx'
      obtain ⟨z,hz,hr⟩ := List.mem_map.mp (h.columns y hy)
      exact ⟨y,z,fun _ => ⟨hy,hl,he,hz,hr⟩⟩
    · exact ⟨x,x,fun h' => False.elim (hx h')⟩
  choose g f hf using other
  obtain ⟨s,hs,⟨x,hx⟩,ho⟩ := stable f m hn (fun a ha => (hf a ha).2.2.2.1)
  let j := fun a => if a ∈ s then g a else a
  have same : ∀ a ∈ m, src (j a) = src a := by
    intro a ha
    unfold j; split
    · exact (hf a ha).2.1
    · rfl
  have onto : m.map dst ⊆ (m.map j).map dst := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    by_cases hsa : a ∈ s
    · obtain ⟨b,hb,rfl⟩ := ho a hsa
      exact List.mem_map.mpr ⟨j b,List.mem_map_of_mem (hs hb),by
        rw [show j b=g b from if_pos hb]; exact (hf b (hs hb)).2.2.2.2.symm⟩
    · exact List.mem_map.mpr ⟨j a,List.mem_map_of_mem ha,by rw [show j a=a from if_neg hsa]⟩
  have hm : Matching l (m.map j) := by
    constructor
    · intro y hy
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      unfold j; split
      · exact (hf b hb).1
      · exact h.sub hb
    · rw [List.map_map,List.map_congr_left (f:=src ∘ j) (g:=src) same]; exact h.left
    · exact h.right.perm ((h.right.subperm onto).perm_of_length_le (by simp))
  have hi : j x ∈ m := h.only _ hm (by simp) (List.mem_map_of_mem (hs hx))
  have he := h.toMatching.src_unique hi (hs hx) (same x (hs hx))
  exact (hf x (hs hx)).2.2.1 ((show j x = g x from if_pos hx).symm.trans he)

theorem mem_col : e ∈ col v l ↔ e ∈ l ∧ dst e = v := by simp [col,Trie.segment]
theorem mem_drop : e ∈ dropCol v l ↔ e ∈ l ∧ dst e ≠ v := by simp [dropCol]
theorem mem_row : e ∈ row u l ↔ e ∈ l ∧ src e = u := by simp [row,Trie.segment]
theorem partition (l : EList) (v : ℕ) : (col v l ++ dropCol v l).Perm l :=
  List.filter_append_perm _ _

theorem Alone.smaller (h : Alone l m) (he : e ∈ m) (hs : single l e) :
    Alone (dropCol (dst e) l) (m.erase e) := by
  have hm : ∀ a ∈ m.erase e, dst a ≠ dst e := by
    intro a ha he'
    exact h.toMatching.nodup.not_mem_erase
      (h.toMatching.dst_unique (List.erase_subset ha) he he' ▸ ha)
  refine ⟨⟨fun a ha => mem_drop.mpr ⟨h.sub (List.erase_subset ha),hm a ha⟩,
    h.left.sublist (List.erase_sublist.map _),h.right.sublist (List.erase_sublist.map _)⟩,
    h.nodupList.sublist List.filter_sublist,?_,?_,?_⟩
  · intro a ha
    obtain ⟨hl,hne⟩ := mem_drop.mp ha
    obtain ⟨b,hb,hb'⟩ := List.mem_map.mp (h.rows a hl)
    have hn : b ≠ e := fun eq => hne (congrArg dst (hs _ hl (hb'.symm.trans (congrArg src eq))))
    exact List.mem_map.mpr ⟨b,(List.mem_erase_of_ne hn).mpr hb,hb'⟩
  · intro a ha
    obtain ⟨hl,hne⟩ := mem_drop.mp ha
    obtain ⟨b,hb,hb'⟩ := List.mem_map.mp (h.columns a hl)
    have hn : b ≠ e := fun eq => hne (hb'.symm.trans (congrArg dst eq))
    exact List.mem_map.mpr ⟨b,(List.mem_erase_of_ne hn).mpr hb,hb'⟩
  · intro r hr hh
    have hd : ∀ a ∈ r, dst a ≠ dst e := fun _ ha => (mem_drop.mp (hr.sub ha)).2
    have sub : r ⊆ l := fun _ ha => (mem_drop.mp (hr.sub ha)).1
    have ht : Matching l r := ⟨sub,hr.left,hr.right⟩
    have hl : src e ∉ r.map src := by
      intro hx
      obtain ⟨a,ha,ha'⟩ := List.mem_map.mp hx
      exact hd a ha (congrArg dst (hs a (sub ha) ha'))
    have hw : dst e ∉ r.map dst := by
      intro hx
      obtain ⟨a,ha,ha'⟩ := List.mem_map.mp hx
      exact hd a ha ha'
    have hul : (e::r).length = m.length := by
      rw [List.length_cons,hh,List.length_erase_of_mem he]
      have := List.length_pos_of_mem he; omega
    have hx := h.only _ (ht.cons (h.sub he) hl hw) hul
    intro a ha
    exact (List.mem_erase_of_ne (fun eq => hd a ha (congrArg dst eq))).mpr
      (hx (List.mem_cons_of_mem _ ha))

theorem Alone.row_eq (h : Alone l m) (he : e ∈ m) (hs : single l e) :
    row (src e) l = [e] := by
  have hd : (row (src e) l).Nodup := h.nodupList.sublist List.filter_sublist
  have h₁ : row (src e) l ⊆ [e] := by
    intro a ha
    obtain ⟨hl,hu⟩ := mem_row.mp ha
    exact List.mem_singleton.mpr (hs _ hl hu)
  have h₂ : e ∈ row (src e) l := mem_row.mpr ⟨h.sub he,rfl⟩
  have hh := (hd.subperm h₁).length_le
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (show (row (src e) l).length=1 by
    have := List.length_pos_of_mem h₂; simp only [List.length_singleton] at hh; omega)
  rw [ha] at h₂ ⊢
  rw [List.mem_singleton.mp h₂]

theorem Alone.forced (h : Alone l m) (hrow : row u l = [e]) :
    e ∈ m ∧ single l e := by
  have hx := (mem_row.mp (show e ∈ row u l by simp [hrow])).2
  have hs : single l e := fun a ha he => List.mem_singleton.mp
    (hrow ▸ (mem_row.mpr ⟨ha,he.trans hx⟩ : a ∈ row u l))
  obtain ⟨a,ha,he⟩ := List.mem_map.mp (h.rows e (mem_row.mp (show e ∈ row u l by simp [hrow])).1)
  exact ⟨hs _ (h.sub ha) he ▸ ha,hs⟩
end
end Peel
end WM.Near
