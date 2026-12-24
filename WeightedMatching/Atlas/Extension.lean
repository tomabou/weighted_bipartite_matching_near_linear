import WeightedMatching.Atlas.Columns
namespace WM.Atlas.Chart
open Route.Refine Finset
open Layer (Base Arc SetE L R)
open Scale (Vec indicator)
open Lift (Net Diagram)
noncomputable section
variable (C : Chart)

def flatten (p : Tower.Price) : Vec ℕ :=
  fun u => if u=C.top then 0 else C.atNode p u
def total (p : Vec ℕ) := ∑ u ∈ C.nodes, C.atNode C.capacity u*|C.diff p u|

variable {C} {i j v : ℕ} {F : SetE} {b : Vec ℕ} {r : ℝ} {p : Tower.Price}
theorem flat_key (hi : i<C.h) (hj : j<2^C.n) (p : Tower.Price) :
    C.flatten p (C.key i j)=p i j := by rw [flatten,if_neg (key_lt hi hj).ne,at_key hj]
@[simp] theorem flat_root (C : Chart) (p : Tower.Price) : C.flatten p C.top=0 := by simp [flatten]

namespace Sound
variable (h : C.Sound)
include h
theorem flat_leaf (hv : v<2^C.n) (p : Tower.Price) : C.flatten p (C.leaf v)=p 0 v := by
  rw [leaf,if_pos hv]; simpa only [key_zero] using flat_key h.height hv p
theorem flat_father (hp : p C.line.length=0) (hi : i<C.h)
    (hj : j ∈ Route.Refine.names C.B.X (C.here i)) :
    C.flatten p (C.father i j)=p (i+1) (Tower.parent C.B.X C.line i j) := by
  rw [Chart.father]; split
  · next he =>
    apply flat_key he.1
    obtain ⟨v,hv,rfl⟩ := mem_names.mp hj
    rw [h.parent he.1 hv]; exact h.fit he.1 hv
  · next he =>
    have hx : i+1=C.line.length := by
      have hn : ¬i+1<C.h := fun hh => he ⟨hh,hj⟩
      rw [line,Canopy.profile_length]; omega
    rw [flat_root,hx,hp]; rfl

theorem row (hp : p C.line.length=0) (hi : i<C.h) :
    (∑ j ∈ range (2^C.n), C.atNode C.capacity (C.key i j)*|C.diff (C.flatten p) (C.key i j)|)=
      Tower.rowCost C.B.X C.a.H C.line p i := by
  rw [Tower.rowCost,level hi,Tower.cost]
  have hs : Route.Refine.names C.B.X (C.here i) ⊆ range (2^C.n) :=
    fun j hj => mem_range.mpr (h.names i hi j hj)
  refine Eq.trans (sum_subset hs ?_).symm (sum_congr rfl ?_)
  · intro j hj he
    rw [at_key (mem_range.mp hj),capacity,Partition.cut_out he,zero_mul]
  · intro j hj
    have hm := h.names _ hi _ hj
    rw [at_key hm,diff_key hm,flat_key hi hm,h.flat_father hp hi hj]
    rfl
theorem variation (hp : p C.line.length=0) :
    C.total (C.flatten p)=Tower.variation C.B.X C.a.H C.line p := by
  rw [total,nodes,grid_sum,Tower.variation,show C.line.length=C.h from Canopy.profile_length ..]
  exact sum_congr rfl fun i hi => h.row hp (mem_range.mp hi)
theorem extend {χ : ℕ} (hex : Tower.Extends C.B C.a.H C.line χ)
    (hf : ∀ e ∈ F, L e<2^C.n ∧ R e<2^C.n)
    (b : Vec ℕ) (r : ℝ) (z : Vec ℕ) :
    let T := C.diagram F b r
    ∃ q, T.Agree (T.down q) z ∧ Scale.norm T.nodes T.a (T.diff q) ≤
      (χ:ℝ) * Scale.norm T.H T.G.w (T.G.D.B z) := by
  obtain ⟨p,hz,hp,ht⟩ := hex z
  refine ⟨C.flatten p,?_,?_⟩
  · intro e he
    have ha : L e<2^C.n ∧ R e<2^C.n := by
      rcases mem_union.mp he with he|he
      · obtain ⟨hl,hr⟩ := C.B.ends _ (h.sub he)
        exact ⟨h.vertices _ hl,h.vertices _ hr⟩
      · exact hf _ he
    change C.flatten p (C.leaf (L e))-C.flatten p (C.leaf (R e))=z (L e)-z (R e)
    rw [h.flat_leaf ha.1,h.flat_leaf ha.2,hz]
  · rw [show (C.diagram F b r).a=C.atNode C.capacity from funext (h.a_eq F b r)]
    exact (h.variation hp).trans_le ht
end Sound
end
end WM.Atlas.Chart
