import WeightedMatching.Layer.Create
namespace WM.Layer
open Finset Route.Refine Route.Cut Trie
open Route (Verts)
noncomputable section

abbrev Index := (Bags Arc × Bags Arc) × T Bool
def build (n : ℕ) (l : List Arc) : Index := ((group n L l,group n R l),.empty)
def hide (n : ℕ) (t : Index) (e : Arc) : Index := (t.1,put n t.2 (key e,true))
def live (n : ℕ) (t : Index) (e : Arc) := !(get n t.2 (key e)).isSome
def adj (n : ℕ) (t : Index) (v : ℕ) := bucket n t.1.1 v ++ bucket n t.1.2 v
def raw (n : ℕ) (t : Index) (w : List ℕ) := w.flatMap (adj n t)
def entries (n : ℕ) (t : Index) (l : List Arc) := (unique n key l).filter (live n t)
def select (n : ℕ) (t : Index) (w : List ℕ) :=
  let l := raw n t w
  (w.length+l.length,entries n t l)

structure Address (B : Base) (n : ℕ) : Prop where
  vertices : Route.Tally.Fit n B.X
  edges : ∀ e ∈ B.E, key e < 2^n
structure Current (B : Base) (n : ℕ) (H : SetE) (t : Index) : Prop extends Address B n where
  sub : H ⊆ B.E
  test : ∀ e ∈ B.E, live n t e ↔ e ∈ H
  row : ∀ v ∈ B.X, ∀ e, e ∈ adj n t v ↔ e ∈ B.E ∧ (L e=v ∨ R e=v)
  degree : ∀ v ∈ B.X, (adj n t v).length=Layer.degree B.E ones id v

variable {G : Model} {B : Base} {X : Verts} {H : SetE} {t : Index} {w : List ℕ}
  {l : List Arc} {e : Arc} {n v : ℕ}

theorem Model.address (h : Route.Tally.Fit G.a.n G.X) : Address G.toBase G.a.n :=
  ⟨h,fun _ he => (G.fit _ he).trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.le_add_right _ _).trans G.length))⟩

theorem segment_length (f : Arc → ℕ) (hn : l.Nodup) (v : ℕ) :
    (segment f l v).length=∑ e ∈ l.toFinset, if f e=v then 1 else 0 := by
  unfold segment; rw [← List.toFinset_card_of_nodup (hn.filter _),← card_filter]
  exact congrArg card (by ext; simp)

theorem current_build (h : Address B n) (hn : l.Nodup) (he : l.toFinset=B.E) :
    Current B n B.E (build n l) := by
  have hl : Bounded n L l := fun _ hm => h.vertices _ (B.ends _ (he ▸ List.mem_toFinset.mpr hm)).1
  have hr : Bounded n R l := fun _ hm => h.vertices _ (B.ends _ (he ▸ List.mem_toFinset.mpr hm)).2
  refine ⟨h,Subset.rfl,fun e hm => by simp [live,build,hm],?_,?_⟩
  · intro v hv e
    unfold adj build
    simp only [bucket_group hl (h.vertices _ hv),bucket_group hr (h.vertices _ hv)]
    simp [segment,← he]; tauto
  · intro v hv
    unfold adj build
    simp only [bucket_group hl (h.vertices _ hv),bucket_group hr (h.vertices _ hv),
      List.length_append,segment_length _ hn,he,degree,ones,one_mul,hits,id,← sum_add_distrib]

namespace Current
variable (h : Current B n H t)
include h
theorem hide (he : e ∈ H) : Current B n (H.erase e) (Layer.hide n t e) := by
  refine ⟨h.toAddress,(erase_subset ..).trans h.sub,?_,h.row,h.degree⟩
  intro f hf
  have ht := h.edges e (h.sub he)
  have hh := h.edges f hf
  rw [live,Layer.hide,put,get_set _ _ _ ht hh]
  by_cases hfe : f=e
  · subst f; simp
  · have hk : key f ≠ key e := fun hh => hfe (B.keys _ hf _ (h.sub he) hh)
    have hl := h.test f hf
    simp [live,hk,hfe] at hl ⊢; exact hl

theorem mem_raw (hw : w.toFinset ⊆ B.X) (e : Arc) :
    e ∈ raw n t w ↔ e ∈ touch B.E w.toFinset := by
  rw [raw,List.mem_flatMap,mem_touch]
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨hu,hx⟩ := (h.row v (hw (List.mem_toFinset.mpr hv)) e).mp he
    refine ⟨hu,?_⟩
    rcases hx with hx|hx
    · left; rw [hx]; exact List.mem_toFinset.mpr hv
    · right; rw [hx]; exact List.mem_toFinset.mpr hv
  · rintro ⟨he,hx|hx⟩
    · exact ⟨_,List.mem_toFinset.mp hx,(h.row _ (hw hx) e).mpr ⟨he,.inl rfl⟩⟩
    · exact ⟨_,List.mem_toFinset.mp hx,(h.row _ (hw hx) e).mpr ⟨he,.inr rfl⟩⟩
theorem length_raw (hn : w.Nodup) (hw : w.toFinset ⊆ B.X) :
    (raw n t w).length = volume (Layer.degree B.E ones id) w.toFinset := by
  rw [raw,List.length_flatMap,← List.sum_toFinset _ hn]
  exact sum_congr rfl fun v hv => h.degree v (hw hv)

theorem select (hn : w.Nodup) (hw : w.toFinset ⊆ B.X) :
    let u := Layer.select n t w
    u.1 = w.length + volume (Layer.degree B.E ones id) w.toFinset ∧
    u.2.Nodup ∧ u.2.toFinset=touch H w.toFinset := by
  have hu : ∀ e ∈ raw n t w, e ∈ B.E := fun e he => (mem_touch.mp ((h.mem_raw hw e).mp he)).1
  have hb : Bounded n key (raw n t w) := fun e he => h.edges _ (hu _ he)
  have hk : Keyed key (raw n t w) := fun e he f hf => B.keys _ (hu e he) _ (hu f hf)
  refine ⟨congrArg (w.length+·) (h.length_raw hn hw),(nodup hb).filter _,?_⟩
  ext e
  simp only [Layer.select,entries,List.mem_toFinset,List.mem_filter,mem_unique hb hk,h.mem_raw hw,mem_touch]
  by_cases he : e ∈ B.E
  · rw [h.test _ he]; tauto
  · have : e ∉ H := fun he' => he (h.sub he')
    tauto
end Current
end
end WM.Layer
