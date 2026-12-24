import WeightedMatching.Save.Rank

/-! A stored group is represented by the union of its present block
and a disjoint set of unmarked leaves that split away since the last
reset. A whole current block is either in or out of this difference. -/
namespace WM.Save
open Route.Refine Route.Cut Finset
open Route (Verts)
open Tower (boundary)
open Layer (Base SetE Arc)
noncomputable section
abbrev Slot := Verts × ℝ
abbrev Cache := ℕ → Slot
def blank : Slot := (∅,0)
def empty : Cache := fun _ => blank
def memory (X : Verts) (r : Owners) (i : ℕ) (a : Slot) := fiber X r i ∪ a.1
def stored (X Z : Verts) (r : Owners) (i : ℕ) (a : Slot) :=
  if i ∈ names Z r then memory X r i a else ∅
def clean (B : Base) (H : SetE) (Z : Verts) (r : Owners) (i : ℕ) : Slot :=
  (∅,if i ∈ names Z r then cut B H r i else 0)

structure Fits (B : Base) (k : ℕ) (H : SetE) (Z : Verts) (r : Owners) (i : ℕ) (a : Slot) : Prop where
  sub : a.1 ⊆ B.X
  full : ∀ v ∈ a.1, fiber B.X r (r v) ⊆ a.1
  free : ∀ v ∈ a.1, ¬lit Z r (r v)
  none : ¬lit Z r i → a=blank
  bound : Bounded k a.2
  lower : lit Z r i → boundary H (memory B.X r i a) ≤ a.2
def Tight (B : Base) (H : SetE) (r : Owners) (i : ℕ) (a : Slot) :=
  a.2 ≤ 2*cut B H r i
structure Shape (B : Base) (k : ℕ) (H : SetE) (Z : Verts) (r : Owners) (c : Cache) : Prop where
  rows : ∀ i, Fits B k H Z r i (c i)
  sep : ∀ i j, i≠j → Disjoint (c i).1 (c j).1
structure Valid (B : Base) (k : ℕ) (H : SetE) (Z : Verts) (r : Owners) (c : Cache) : Prop
    extends Shape B k H Z r c where
  tight : ∀ i, Tight B H r i (c i)

def stamp (k n : ℕ) (c : Cache) := ∑ i ∈ range (2^n), rank k (c i).2
def bank (n : ℕ) (m : Mass) (c : Cache) := ∑ i ∈ range (2^n), volume m (c i).1

variable {B : Base} {H F : SetE} {X Z : Verts} {k n N i j v : ℕ} {r q : Owners}
  {a : Slot} {c : Cache}
theorem cut_nonneg (hs : H ⊆ B.E) (r : Owners) (i : ℕ) : 0 ≤ cut B H r i := by
  rw [cut,boundary_eq]; exact total_nonneg ((filter_subset ..).trans hs)
theorem clean_ok (b : Ruler.Limits B n k N) (hs : H ⊆ B.E) (Z : Verts) (r : Owners) (i : ℕ) :
    Fits B k H Z r i (clean B H Z r i) ∧ Tight B H r i (clean B H Z r i) := by
  have := cut_nonneg hs r i
  refine ⟨⟨empty_subset _,by simp [clean],by simp [clean],fun h => ?_,?_,fun h => ?_⟩,?_⟩
  · simp [clean,show i ∉ names Z r from h,blank]
  · simp only [clean]; split
    · exact bounded b hs _
    · exact bounded_zero _
  · simp [clean,show i ∈ names Z r from h,memory,cut]
  · simp only [Tight,clean]; split <;> linarith
theorem empty_ok (b : Ruler.Limits B n k N) (hs : H ⊆ B.E) (r : Owners) :
    Valid B k H ∅ r empty := by
  have h := fun i => clean_ok b hs ∅ r i
  simp only [clean,names,image_empty,notMem_empty,if_false] at h
  exact ⟨⟨fun i => (h i).1,by simp [empty,blank]⟩,fun i => (h i).2⟩
@[simp] theorem stamp_empty (k n : ℕ) : stamp k n empty=0 := by simp [stamp,empty,blank]
@[simp] theorem bank_empty (n : ℕ) (m : Mass) : bank n m empty=0 := by simp [bank,empty,blank,volume]

namespace Fits
variable (h : Fits B k H Z r i a)
include h
theorem host (hv : v ∈ a.1) : lit Z r i := by
  by_contra hh; rw [h.none hh] at hv; simp [blank] at hv
theorem apart : Disjoint (fiber B.X r i) a.1 :=
  disjoint_left.mpr fun v hu hv => h.free v hv ((mem_fiber.mp hu).2.symm ▸ h.host hv)
theorem unmarked (hv : v ∈ a.1) : v ∉ Z := fun hz => h.free v hv (lit.mark hz r)
theorem cap : boundary H (stored B.X Z r i a) ≤ a.2 := by
  unfold stored; split
  · exact h.lower (by assumption)
  · have := h.bound.1; simpa [boundary,Scale.indicator] using this
theorem shrink (hs : H ⊆ B.E) (hf : F ⊆ H) : Fits B k F Z r i a :=
  { h with lower := fun h' => (boundary_mono hs hf _).trans (h.lower h') }
end Fits

theorem shape_update (h : Shape B k H Z r c) (i : ℕ)
    (ha : Fits B k H Z r i a) (hd : ∀ j, j≠i → Disjoint a.1 (c j).1) :
    Shape B k H Z r (Function.update c i a) := by
  constructor
  · intro j; by_cases he : j=i
    · subst j; simp [ha]
    · rw [Function.update_of_ne he]; exact h.rows _
  · intro j z hj
    by_cases he : j=i
    · subst j; rw [Function.update_self,Function.update_of_ne hj.symm]; exact hd _ hj.symm
    rw [Function.update_of_ne he]
    by_cases ha : z=i
    · subst z; rw [Function.update_self]; exact (hd _ he).symm
    rw [Function.update_of_ne ha]; exact h.sep _ _ hj

theorem adjust {f : Slot → ℕ} (hi : i < 2^n) (c : Cache) (a : Slot) :
    (∑ j ∈ range (2^n), f (Function.update c i a j))+f (c i)=
      (∑ j ∈ range (2^n), f (c j))+f a := by
  have hm := mem_range.mpr hi
  rw [← sum_erase_add _ _ hm,← sum_erase_add (range (2^n)) (fun j => f (c j)) hm,Function.update_self,
    add_right_comm]
  congr 2
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

end
end WM.Save
