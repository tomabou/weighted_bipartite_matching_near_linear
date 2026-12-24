import WeightedMatching.Mirror.Number
import WeightedMatching.Direct.Query

/-! Active vertices only, on a common index set used by both sides of
the enlarged graph. No pass depends on the number of isolated vertices. -/
namespace WM.Mirror
open Direct (left right)

variable {W : Type}

def keys (E : Edges W) : List ℕ := E.foldl (fun l e => left (src e)::right (dst e)::l) []
def layout (E : Edges W) (s : Map) := assign (keys E) s

def L (a : Index) (e : Edge W) := rank a.2 (left (src e))
def R (a : Index) (e : Edge W) := rank a.2 (right (dst e))

structure Layout (G : Instance W) (a : Index) : Prop where
  size : a.1 ≤ 2*G.m
  bound : a.1 ≤ G.n
  smallL : ∀ e ∈ G.edges, L a e < a.1
  smallR : ∀ e ∈ G.edges, R a e < a.1
  apart : ∀ e ∈ G.edges, ∀ f ∈ G.edges, L a e ≠ R a f
  uniqueL : ∀ e ∈ G.edges, ∀ f ∈ G.edges, L a e = L a f → src e = src f
  uniqueR : ∀ e ∈ G.edges, ∀ f ∈ G.edges, R a e = R a f → dst e = dst f

theorem keys_snoc (E : Edges W) (e : Edge W) :
    keys (E++[e]) = left (src e)::right (dst e)::keys E := by
  simp [keys]

theorem keys_length (E : Edges W) : (keys E).length = 2*E.length := by
  induction E using List.reverseRecOn with
  | nil => rfl
  | append_singleton E e ih =>
    rw [keys_snoc,List.length_cons,List.length_cons,ih,List.length_append]
    simp only [List.length_cons,List.length_nil]
    omega

theorem keys_mem (E : Edges W) (i : ℕ) :
    i ∈ keys E ↔ ∃ e ∈ E, left (src e) = i ∨ right (dst e) = i := by
  induction E using List.reverseRecOn with
  | nil => simp [keys]
  | append_singleton E e ih =>
    rw [keys_snoc]
    simp only [List.mem_cons,ih,List.mem_append,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
    rw [eq_comm (a:=i) (b:=left (src e)),eq_comm (a:=i) (b:=right (dst e))]
    simp only [or_assoc,or_comm]

theorem key_card (G : Instance W) : (keys G.edges).toFinset.card ≤ G.n := by
  have h : (keys G.edges).toFinset ⊆
      (Finset.range G.l).image left ∪ (Finset.range G.r).image right := by
    intro i hi
    obtain ⟨e,he,hl|hr⟩ := (keys_mem _ _).mp (List.mem_toFinset.mp hi)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨_,Finset.mem_range.mpr (G.bounds e he).1,hl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨_,Finset.mem_range.mpr (G.bounds e he).2,hr⟩)
  apply (Finset.card_le_card h).trans
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add (Finset.card_image_le.trans_eq (Finset.card_range _))
    (Finset.card_image_le.trans_eq (Finset.card_range _))

theorem layout_spec (G : Instance W) (s : Map) : Layout G (layout G.edges s) := by
  have h := assign_spec (keys G.edges) s
  have hl (e : Edge W) (he : e ∈ G.edges) : left (src e) ∈ (keys G.edges).toFinset :=
    List.mem_toFinset.mpr ((keys_mem _ _).mpr ⟨e,he,Or.inl rfl⟩)
  have hr (e : Edge W) (he : e ∈ G.edges) : right (dst e) ∈ (keys G.edges).toFinset :=
    List.mem_toFinset.mpr ((keys_mem _ _).mpr ⟨e,he,Or.inr rfl⟩)
  refine ⟨h.size.trans_le ((List.toFinset_card_le _).trans_eq (keys_length _)),
    h.size.trans_le (key_card G),fun _ he => h.small _ (hl _ he),
    fun _ he => h.small _ (hr _ he),?_,?_,?_⟩
  · intro e he f hf ha
    have := h.unique _ (hl _ he) _ (hr _ hf) ha
    unfold left right at this
    omega
  · intro e he f hf ha
    have := h.unique _ (hl _ he) _ (hl _ hf) ha
    unfold left at this
    omega
  · intro e he f hf ha
    have := h.unique _ (hr _ he) _ (hr _ hf) ha
    unfold right at this
    omega

end WM.Mirror
