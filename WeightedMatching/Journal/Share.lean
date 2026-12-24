import WeightedMatching.Journal.Erase

namespace WM.Route.Journal
open Repair Cut Finset
def restrict (U : Verts) (l : Paths) := l.filter fun p => here U p.2

variable {E : Edges} {V : Verts} {u v n c : ℕ} {p : Path} {e : Edge} {j : Log} {l : Paths}

theorem paths_restrict (V : Verts) (l : Paths) :
    paths (restrict V l) = localize V (paths l) := by
  rw [localize,paths,paths,List.filter_map]; rfl

theorem touching (h : Walk E u p v) (hi : Intact E V) (he : e ∈ induced E V)
    (ht : ∃ d ∈ p, d.1 = e) : u ∈ V := by
  induction h with
  | nil => simp at ht
  | @step d p hw hd ih =>
    obtain ⟨a,ha,he'⟩ := ht
    rcases List.mem_cons.mp ha with rfl|ha
    · apply (hi.separate hw).1.mpr
      subst e
      obtain ⟨_,hs,ht⟩ := mem_filter.mp he
      unfold tail; split <;> assumption
    · exact ih ⟨a,ha,he'⟩

theorem Valid.share (h : Valid n E c j l) (hi : Intact E V) (hp : Routes E (paths l) c) :
    Valid n (induced E V) c j (restrict V l) := by
  have hh := h.sub (show induced E V ⊆ E from filter_subset _ _)
  refine ⟨(List.filter_sublist.map Prod.fst).nodup h.keys,
    fun _ hx => h.live _ (List.mem_filter.mp hx).1,h.future,hh.size,hh.small,?_⟩
  intro e he t
  rw [hh.ref _ he]
  constructor
  · rintro ⟨a,ha,hu,ht⟩
    have hc := touching (hp.walk _ (List.mem_map_of_mem ha)) hi he ((uses_iff _ _).mp hu)
    exact ⟨a,List.mem_filter.mpr ⟨ha,decide_eq_true hc⟩,hu,ht⟩
  · rintro ⟨a,ha,hu,ht⟩; exact ⟨a,(List.mem_filter.mp ha).1,hu,ht⟩

end WM.Route.Journal
