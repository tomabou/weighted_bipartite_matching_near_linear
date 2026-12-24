import WeightedMatching.Repair.Rebuild

namespace WM.Route.Repair
open Cut Finset

def uses (e : Edge) (a : Shipment) := decide (e ∈ (steps a).map Prod.fst)
def doomed (e : Edge) (l : Walks) := l.filter (uses e)
def survivors (e : Edge) (l : Walks) := l.filter fun a => !uses e a
def here (U : Verts) (s : Shipment) := decide ((startOf s).1 ∈ U)
def localize (U : Verts) (l : Walks) := l.filter (here U)
def outside (U : Verts) (l : Walks) := l.filter fun a => !here U a
def Intact (E : Edges) (U : Verts) := ∀ e ∈ E, e.2.1 ∈ U ↔ e.2.2 ∈ U

variable {V U S : Verts} {E F : Edges} {m γ r : Mass} {b k c a z : ℕ}
  {l y : Walks} {e : Edge} {s : Shipment}

theorem uses_iff (e : Edge) (s : Shipment) : uses e s ↔ ∃ d ∈ steps s, d.1 = e :=
  decide_eq_true_iff.trans List.mem_map

theorem kept (h : s ∈ survivors e l) : s ∈ l ∧ ∀ d ∈ steps s, d.1 ≠ e := by
  obtain ⟨ha,hb⟩ := List.mem_filter.mp h
  exact ⟨ha,fun d hd he => (show ¬ uses e s by simpa using hb) (uses_iff _ _ |>.mpr ⟨d,hd,he⟩)⟩

theorem split_doomed (e : Edge) (l : Walks) : (survivors e l ++ doomed e l).Perm l := by
  exact List.perm_append_comm.trans (List.filter_append_perm _ _)

theorem no_edge {u v : ℕ} {p : Path} (h : Walk E u p v)
    (h' : ∀ d ∈ p, d.1 ≠ e) : Walk (E.erase e) u p v := by
  induction h with
  | nil => exact .nil
  | step _ he ih =>
    exact (ih fun _ hm => h' _ (List.mem_cons_of_mem _ hm)).step
      (mem_erase.mpr ⟨h' _ List.mem_cons_self,he⟩)

theorem subset_load (h : y.Sublist l) (e : Edge) :
    crossing (joined y) e ≤ crossing (joined l) e := by
  exact ((h.flatMap steps).filter _).length_le

theorem Certificate.erase (h : Certificate V E m γ b k c r l) (e : Edge) :
    Certificate V (E.erase e) m γ b k c (fun v => r v+degree (doomed e l) v) (survivors e l) := by
  have hp := split_doomed e l
  refine ⟨h.inside.sub List.filter_sublist.subset,⟨fun _ ha => no_edge
    (h.paths.walk _ (kept ha).1) (kept ha).2,
    fun f => (subset_load List.filter_sublist f).trans (h.paths.load f)⟩,?_,?_⟩
  · intro v hv
    have hh := h.bound v hv
    rw [← degree_perm hp,degree_append] at hh
    omega
  · intro S hu hl
    have hc := h.cut S hu hl
    rw [← boundary_perm hp,boundary_append] at hc
    apply hc.trans
    apply Nat.mul_le_mul_left
    have he := boundary_le (doomed e l) S
    unfold volume at he ⊢; rw [sum_add_distrib]
    omega

theorem Intact.separate (h : Intact E U) {u v : ℕ} {p : Path} (hp : Walk E u p v) :
    (u ∈ U ↔ v ∈ U) ∧ (u ∈ U → Walk (induced E U) u p v) := by
  induction hp with
  | nil => exact ⟨Iff.rfl,fun _ => .nil⟩
  | @step d p hw hd ih =>
    have he := h d.1 hd
    have hh : tail d ∈ U ↔ head d ∈ U := by
      cases hj : d.2 <;> simp only [tail,head,hj,Bool.false_eq_true,if_false,if_true]
      · exact he.symm
      · exact he
    refine ⟨ih.1.trans hh,fun hu => (ih.2 hu).step (mem_filter.mpr ⟨hd,?_⟩)⟩
    have ht := ih.1.mp hu
    have ha := hh.mp ht
    cases hj : d.2 <;> simp [tail,head,hj] at ht ha <;> exact ⟨by assumption,by assumption⟩

theorem boundary_local (h : Routes E l c) (hu : Intact E U) (hs : S ⊆ U) :
    boundary (localize U l) S = boundary l S := by
  have hp : (localize U l ++ outside U l).Perm l := List.filter_append_perm _ _
  have hh : boundary (outside U l) S = 0 := by
    unfold boundary Game.cost
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    intro e he
    obtain ⟨s,ht,rfl⟩ := List.mem_map.mp he
    have hs' := (List.mem_filter.mp ht).1
    have ha : (startOf s).1 ∉ U := by simpa [here,← Bool.not_eq_true] using (List.mem_filter.mp ht).2
    have hb := mt (hu.separate (h.walk _ hs')).1.mpr ha
    have hv : (startOf s).1 ∉ S := fun he => ha (hs he)
    have hv' : (endOf s).1 ∉ S := fun he => hb (hs he)
    simp [Game.link,Game.cross,hv,hv']
  rw [← boundary_perm hp,boundary_append,hh,add_zero]

theorem Certificate.localize (h : Certificate V E m γ b k c r l)
    (hs : U ⊆ V) (hu : Intact E U) :
    Certificate U (induced E U) m γ b k c r (Repair.localize U l) := by
  have hd : ∀ s ∈ Repair.localize U l, (startOf s).1 ∈ U ∧
      Walk (induced E U) (startOf s).1 (steps s) (endOf s).1 := by
    intro s ha
    have hh : (startOf s).1 ∈ U := of_decide_eq_true (List.mem_filter.mp ha).2
    exact ⟨hh,(hu.separate (h.paths.walk _ (List.mem_filter.mp ha).1)).2 hh⟩
  refine ⟨located (fun s ha => ⟨(hd s ha).1,
    (hu.separate (h.paths.walk _ (List.mem_filter.mp ha).1)).1.mp (hd s ha).1⟩),
    ⟨fun s ha => (hd s ha).2,fun _ => (subset_load List.filter_sublist _).trans (h.paths.load _)⟩,
    ?_,?_⟩
  · intro v hv
    have hh := h.bound v (hs hv)
    have hp : (Repair.localize U l ++ outside U l).Perm l := List.filter_append_perm _ _
    rw [← degree_perm hp,degree_append] at hh; omega
  · intro S hx hl
    rw [boundary_local h.paths hu hx]
    exact h.cut _ (hx.trans hs) (hl.trans (volume_mono _ (sdiff_subset_sdiff hs Subset.rfl)))

end WM.Route.Repair
