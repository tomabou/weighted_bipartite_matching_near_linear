import WeightedMatching.Atlas.Chart
namespace WM.Atlas.Chart
open Route.Refine Finset
open Layer (Base Arc SetE L R)
open Scale (Vec indicator)
open Lift (Net Diagram)
noncomputable section
variable (C : Chart)

def tip (v i : ℕ) := if i<C.h then C.key i (C.here i v) else C.top
def diff (x : Vec ℕ) (u : ℕ) := x u-x (C.atNode C.father u)
def col (u v : ℕ) := C.atNode (fun i j => indicator (C.live i j)) u v

variable {C} {i j v u : ℕ}

theorem live_mem (h : C.Sound) (hv : v ∈ C.B.X) (i j : ℕ) : v ∈ C.live i j ↔ C.here i v=j := by
  rw [live]; split
  · next hd =>
    have hn : v≠j := fun he => hd.2 (he ▸ hv)
    have hm : C.here i v≠j := by
      rw [hd.1,h.base,id]; exact hn
    simp [hn,hm]
  · simp [current,hv]
theorem external (hv : v ∉ C.B.X) (i j : ℕ) : v ∈ C.live i j ↔ i=0 ∧ j=v := by
  by_cases he : i=0 ∧ j=v
  · obtain ⟨rfl,rfl⟩ := he; simp [live,direct,hv]
  rw [iff_false_intro he,iff_false]
  simp only [live]; split
  · next hd => exact fun hh => he ⟨hd.1,(mem_singleton.mp hh).symm⟩
  · exact fun hh => hv (fiber_sub _ _ _ hh)

theorem col_key (hj : j<2^C.n) (i v : ℕ) : C.col (C.key i j) v=indicator (C.live i j) v := by
  rw [col,at_key hj]
theorem diff_key (hj : j<2^C.n) (x : Vec ℕ) (i : ℕ) :
    C.diff x (C.key i j)=x (C.key i j)-x (C.father i j) := by
  rw [diff,at_key hj]

namespace Sound
variable (h : C.Sound)
include h
theorem path_sum (x : Vec ℕ) (hv : v ∈ C.B.X) :
    ∑ u ∈ C.nodes, C.diff x u*C.col u v=x v-x C.top := by
  rw [nodes,grid_sum]
  have hh : x v-x C.top=x (C.tip v 0)-x (C.tip v C.h) := by
    simp [tip,h.height,h.base,key_zero]
  rw [hh,← sum_range_sub' (fun i => x (C.tip v i)) C.h]
  apply sum_congr rfl
  intro i hi
  have ht := mem_range.mp hi
  have hj := h.fit ht hv
  rw [sum_eq_single_of_mem (C.here i v) (mem_range.mpr hj)]
  · change C.diff x (C.key i (C.here i v))*C.col (C.key i (C.here i v)) v=_
    rw [diff_key hj,col_key hj,indicator,if_pos ((live_mem h hv ..).mpr rfl),mul_one,h.father ht hv,
      tip,tip,if_pos ht]
  · intro j hj he
    change C.diff x (C.key i j)*C.col (C.key i j) v=_
    rw [col_key (mem_range.mp hj),indicator,if_neg (mt (live_mem h hv ..).mp he.symm),mul_zero]

theorem out_sum (x : Vec ℕ) (hv : v ∉ C.B.X) :
    ∑ u ∈ C.nodes, C.diff x u*C.col u v=x (C.leaf v)-x C.top := by
  have h0 (u : ℕ) (_hm : u ∈ C.nodes) (ha : u≠v) : C.diff x u*C.col u v=0 := by
    have hn : v ∉ C.live (high C.n u) (low C.n u) := by
      intro hx; obtain ⟨he,hh⟩ := (external hv _ _).mp hx
      have := addr_id C.n u; rw [he,hh,addr_zero] at this; exact ha this.symm
    simp only [col,atNode,indicator,if_neg hn,mul_zero]
  by_cases ht : v<2^C.n
  · have he : v ∈ C.nodes := (C.key_zero v) ▸ key_mem h.height ht
    rw [sum_eq_single_of_mem v he h0,leaf,if_pos ht]
    have hd : C.direct 0 v := ⟨rfl,hv⟩
    simp only [diff,col,atNode,high_zero ht,low_zero ht,Chart.father,h.direct_out hd,and_false,if_false,
      live,if_pos hd,indicator,mem_singleton,if_true,mul_one]
  · rw [leaf,if_neg ht,sub_self]
    refine sum_eq_zero fun u hu => ?_
    by_cases he : u=v
    · subst u
      have hl := low_lt C.n v
      have hn : v ∉ C.live (high C.n v) (low C.n v) :=
        fun hx => ht (((external hv _ _).mp hx).2 ▸ hl)
      simp only [col,atNode,indicator,if_neg hn,mul_zero]
    exact h0 u hu he

theorem path (x : Vec ℕ) (v : ℕ) :
    x (C.leaf v)=x C.top+∑ u ∈ C.nodes, C.diff x u*C.col u v := by
  by_cases hv : v ∈ C.B.X
  · rw [h.path_sum x hv,leaf,if_pos (h.vertices _ hv)]; ring
  · rw [h.out_sum x hv]; ring
end Sound
end
end WM.Atlas.Chart
