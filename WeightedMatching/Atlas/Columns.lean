import WeightedMatching.Atlas.Path
namespace WM.Atlas.Chart
open Route.Refine Finset
open Layer (Base Arc SetE L R)
open Scale (Vec indicator)
open Route (Verts)
open Lift (Net Diagram)
noncomputable section

variable {C : Chart} {i j v u : ℕ} {F : SetE} {b : Vec ℕ} {r : ℝ}
theorem current_mem : v ∈ C.current i j ↔ v ∈ C.B.X ∧ C.here i v=j := mem_fiber
theorem past_mem : v ∈ C.past i j ↔ C.active i j ∧ (v ∈ C.current i j ∨ v ∈ (C.slot i j).1) := by
  unfold past active Save.stored Save.lit; split <;> simp_all [Save.memory,current]
theorem past_sub (h : C.Sound) (hi : i<C.h) (j : ℕ) : C.past i j ⊆ C.B.X := by
  intro v hv
  exact (past_mem.mp hv).2.elim (fun hm => (current_mem.mp hm).1)
    (fun hm => ((h.cache _ hi).rows _).sub hm)
theorem live_sub (h : C.Sound) (hj : j<2^C.n) (i : ℕ) : C.live i j ⊆ range (2^C.n) := by
  rw [live]; split
  · exact singleton_subset_iff.mpr (mem_range.mpr hj)
  exact fun _ hm => mem_range.mpr (h.vertices _ (current_mem.mp hm).1)
theorem saved_sub (h : C.Sound) (hi : i<C.h) (hj : j<2^C.n) : C.saved i j ⊆ range (2^C.n) := by
  rw [saved]; split
  · exact singleton_subset_iff.mpr (mem_range.mpr hj)
  exact fun _ hm => mem_range.mpr (h.vertices _ (past_sub h hi j hm))

namespace Sound
variable (h : C.Sound)
include h
theorem fits (hi : i<C.h) (j : ℕ) :
    Save.Fits C.B C.k C.a.H C.a.Z (C.here i) j (C.slot i j) := (h.cache _ hi).rows j
theorem active_name (ha : C.active i j) : j ∈ Route.Refine.names C.B.X (C.here i) :=
  Save.lit.name ha h.marks
theorem current_past (hi : i<C.h) (hv : v ∈ C.a.Z ∨ v ∉ C.B.X) (j : ℕ) :
    v ∈ C.current i j ↔ v ∈ C.past i j := by
  rw [past_mem]
  constructor
  · intro hu
    obtain ⟨hm,he⟩ := current_mem.mp hu
    exact ⟨by rw [← he]; exact Save.lit.mark (hv.resolve_right (not_not.mpr hm)) _,Or.inl hu⟩
  · rintro ⟨_,hm|hm⟩
    · exact hm
    · exact False.elim (hv.elim (h.fits hi j |>.unmarked hm) (fun hn => hn ((h.fits hi j).sub hm)))
theorem coincide (hi : i<C.h) (hv : v ∈ C.a.Z ∨ v ∉ C.B.X) (j : ℕ) :
    indicator (C.live i j) v=indicator (C.saved i j) v := by
  simp only [live,saved]; split
  · rfl
  · simp only [indicator,h.current_past hi hv]
theorem outside (hd : C.direct i j) :
    C.current i j=∅ ∧ C.past i j=∅ ∧ C.father i j=C.top := by
  have hu := h.direct_out hd
  refine ⟨eq_empty_of_forall_notMem fun v hv => hu (mem_names.mpr ⟨v,current_mem.mp hv⟩),
    eq_empty_of_forall_notMem fun _ hv => hu (h.active_name (past_mem.mp hv).1),?_⟩
  simp [Chart.father,hu]
theorem live_eq (hv : v ∈ C.B.X) (i j : ℕ) :
    indicator (C.live i j) v=indicator (C.current i j) v := by
  simp [indicator,live_mem h hv,current_mem,hv]
theorem saved_eq (hv : v ∈ C.B.X) (i j : ℕ) :
    indicator (C.saved i j) v=indicator (C.past i j) v := by
  rw [saved]; split
  · next hd => simp [indicator,(h.outside hd).2.1,show v≠j from fun e => hd.2 (e ▸ hv)]
  · rfl
theorem boundary (i j : ℕ) : Tower.boundary C.a.H (C.live i j)=C.capacity i j := by
  change _=Tower.boundary C.a.H (C.current i j)
  refine sum_congr rfl fun e he => ?_
  obtain ⟨hl,hr⟩ := C.B.ends _ (h.sub he)
  rw [h.live_eq hl,h.live_eq hr]
theorem saved_cap (hi : i<C.h) (j : ℕ) : Tower.boundary C.a.H (C.saved i j)≤C.t i j := by
  apply le_trans _ (h.fits hi j).cap
  change Tower.boundary C.a.H _ ≤ Tower.boundary C.a.H (C.past i j)
  apply le_of_eq; refine sum_congr rfl fun e he => ?_
  obtain ⟨hl,hr⟩ := C.B.ends _ (h.sub he)
  rw [h.saved_eq hl,h.saved_eq hr]
theorem t_le (hi : i<C.h) (j : ℕ) : C.t i j ≤ 2*C.capacity i j := (h.cache _ hi).tight j
theorem t_nonneg (hi : i<C.h) (j : ℕ) : 0 ≤ C.t i j := (h.fits hi j).bound.1
theorem t_active (hi : i<C.h) (ht : 0<C.t i j) : C.active i j := by
  by_contra hn; have he := (h.fits hi j).none hn; simp [t,he,Save.blank] at ht
theorem a_eq (F : SetE) (b : Vec ℕ) (r : ℝ) (u : ℕ) :
    (C.diagram F b r).a u=C.atNode C.capacity u := h.boundary _ _
end Sound
end
end WM.Atlas.Chart
