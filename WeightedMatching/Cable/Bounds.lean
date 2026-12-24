import WeightedMatching.Cable.Rows
namespace WM.Cable
open Atlas (Chart)
open Layer (SetE Arc L R key)
open Scale (Vec)
open Finset
noncomputable section

variable {C : Chart} {u i w n : ℕ} {e : Arc} {p : Port}
theorem room.wide (h : room w n) : 8*2^Atlas.next n≤2^w := by
  have hh := Nat.pow_le_pow_right (n:=2) (by decide) h
  rw [pow_add,mul_comm] at hh; exact hh
theorem room.out_lt (h : room w n) (hu : u<2^n) : out u<2^w := by
  have := hu.trans_le (Atlas.next_ge n); have := h.wide; unfold out; omega
theorem room.copy_lt (h : room w n) (hu : u<2^n) : out (2*u+1)<2^w := by
  have := hu.trans_le (Atlas.next_ge n); have := h.wide; unfold out; omega
theorem room.held_lt (h : room w n) (hu : u<2^Atlas.next n) : held u<2^w := by
  have := h.wide; unfold held out; omega
theorem room.cur_lt (h : room w n) (hu : u<2^Atlas.next n) : cur u<2^w := by
  have := h.wide; unfold cur; omega
theorem room.fixed_lt (h : room w n) : fixed<2^w := by
  have := h.wide; have := Atlas.base_pos (Atlas.next n); unfold fixed; omega

theorem line_fits (h : C.Sound) (hw : room w C.n) (ht : C.top<2^Atlas.next C.n)
    (he : e ∈ C.a.H) (b : Vec ℕ) : Fits w (width C.h) (line C b e) := by
  refine ⟨(length_line ..).le,?_⟩
  intro p hp
  rw [line,List.mem_cons] at hp
  rcases hp with rfl|hp
  · exact pin_ok hw.fixed_lt _
  · obtain ⟨i,hi,hp⟩ := List.mem_flatMap.mp hp
    have hi' := List.mem_range.mp hi
    obtain ⟨hl,hr⟩ := C.B.ends _ (h.sub he)
    have hv : ∀ u ∈ C.nodes, u<2^Atlas.next C.n := fun _ hu => Nat.lt_trans (mem_range.mp hu) ht
    rcases List.mem_append.mp hp with ha|hb
    · exact pair_ok (hw.cur_lt (hv _ (now_mem h hi' hl))) (hw.cur_lt (hv _ (now_mem h hi' hr))) ha
    · exact pair_ok (hw.held_lt (hv _ (past_mem h hi' hl))) (hw.held_lt (hv _ (past_mem h hi' hr))) hb
theorem copies_fits (hw : room w n) (hu : u<2^n) (h : ℕ) : Fits w (width h) (copies u) := by
  refine ⟨Nat.le_add_left 1 _,?_⟩
  intro p hp; cases List.mem_singleton.mp hp
  exact ⟨hw.copy_lt hu,one_ne_zero⟩
end
end WM.Cable
