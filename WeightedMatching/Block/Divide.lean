import WeightedMatching.Block.Entries
namespace WM.Route.Block
open Cut Refine Finset
variable {a : Setup} {z : World} {s : Owners} {t : Board} {l : List ℕ} {i j : ℕ}
  {u : Split} {c k : ℕ} {x : Packet}

namespace Valid
variable (h : Valid a z s t l)
  (hb : Branch a z (z.partOf s i) x k c u)
include h hb
theorem export_change (hz : Sized a z) :
    Change z.X a.n (s ∘ z.r) (note t i u) ((next s t u) ∘ z.r) := by
  refine ⟨h.space hz,?_,hb.nodup,hb.ne,?_,?_,?_⟩
  · rw [outer_names,← World.V,h.names]; simp [note]
  · change u.2.2.toFinset ⊆ fiber _ _ i
    rw [outer_fiber,hb.atoms]
    intro v hv
    exact mem_pre.mpr ⟨(mem_pre.mp hv).1,hb.sub (mem_pre.mp hv).2⟩
  · have hl := hb.light
    unfold World.A World.partOf World.V at hl
    rw [pre_sum,← outer_fiber] at hl
    exact hl
  · intro v hv; simp [next,redirect,note,moved,hb.atoms,hv]
omit h in
theorem parts (j : ℕ) (hj : j < t.1) :
    z.partOf (next s t u) j =
      if j = i then z.partOf s i \ u.2.1.toFinset else z.partOf s j := by
  ext v
  by_cases hv : v ∈ z.V
  · by_cases hs : v ∈ u.2.1.toFinset
    · have he := (mem_fiber.mp (hb.sub hs)).2
      by_cases hij : j=i <;> simp [World.partOf,next,redirect,hv,hs,hj.ne',he,hij,Ne.symm]; omega
    · by_cases hij : j=i <;> simp [World.partOf,next,redirect,hv,hs,hij]
  · split <;> simp [World.partOf,hv]
theorem newest : z.partOf (next s t u) t.1 = u.2.1.toFinset := by
  ext v
  by_cases hs : v ∈ u.2.1.toFinset
  · simp [World.partOf,next,redirect,(mem_fiber.mp (hb.sub hs)).1,hs]
  by_cases hv : v ∈ z.V
  · simp [World.partOf,next,redirect,hv,hs,(h.label hv).ne]
  · simp [World.partOf,hv,hs]
theorem growing (hz : Sized a z) : Refine.names z.V (next s t u) = range (t.1+1) := by
  have := (h.export_change hb hz).growing
  rw [outer_names,outer_names,← World.V] at this
  rw [this,h.names,range_add_one]; rfl

end Valid

variable (hz : Sized a z) (h : Valid a z s t (i::l))
  (hb : Branch a z (z.partOf s i) (a.get t i) k c u)
include hz h

theorem Valid.steady {y : Packet} (hy : Record a z (z.partOf s i) y True) :
    Valid a z s (replace a.n t i y) l := by
  have hi := h.ids i List.mem_cons_self
  refine ⟨h.labels,h.names,fun _ hj => h.ids _ (List.mem_cons_of_mem _ hj),?_⟩
  intro j hj
  rw [get_replace (h.space hz) hi hj]
  by_cases hj' : j=i
  · subst j; rw [if_pos rfl]
    obtain ⟨m,hr,hs⟩ := hy
    exact ⟨m,hr,fun _ => hs trivial⟩
  rw [if_neg hj']
  obtain ⟨m,hr,hs⟩ := h.rows j hj
  exact ⟨m,hr,fun he => hs (by simp [hj',he])⟩

include hb
theorem Valid.fork : Valid a z (next s t u) (Block.fork a.n t i u) (i::t.1::l) := by
  have hi := h.ids i List.mem_cons_self
  refine ⟨h.labels.assign hz.support _ (hb.sub.trans (fiber_sub _ _ _)),h.growing hb hz,?_,?_⟩
  · intro j hj; change j < t.1+1
    rcases List.mem_cons.mp hj with rfl|hj
    · omega
    rcases List.mem_cons.mp hj with rfl|hj
    · omega
    · have := h.ids j (List.mem_cons_of_mem _ hj); omega
  intro j hj; change j < t.1+1 at hj
  rw [get_fork (h.space hz) hi hj]
  by_cases he : j=t.1
  · subst j; rw [if_pos rfl,h.newest hb]
    simpa using hb.right
  have hj' : j < t.1 := by omega
  rw [if_neg he,Valid.parts hb _ hj']
  by_cases hij : j=i
  · subst j; rw [if_pos rfl,if_pos rfl]
    simpa using hb.left
  rw [if_neg hij,if_neg hij]
  simpa [he,hij] using h.rows j hj'

theorem Valid.loss : z.loss (next s t u) = z.loss s+c := by
  have hi := mem_range.mpr (h.ids i List.mem_cons_self)
  have hsum : (∑ j ∈ (range t.1).erase i, (induced z.J (z.partOf (next s t u) j)).card) =
      ∑ j ∈ (range t.1).erase i, (induced z.J (z.partOf s j)).card := by
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    rw [Valid.parts hb j (mem_range.mp hj),if_neg hne]
  have hc : z.kept (next s t u)+c=z.kept s := by
    rw [World.kept,World.kept,h.growing hb hz,h.names,sum_range_succ,h.newest hb,
      ← sum_erase_add _ _ hi,hsum,
      ← sum_erase_add _ (fun j => (induced z.J (z.partOf s j)).card) hi,
      Valid.parts hb i (mem_range.mp hi),if_pos rfl]
    have := hb.cut; omega
  have := z.loss_add s; have := z.loss_add (next s t u); omega

end WM.Route.Block
