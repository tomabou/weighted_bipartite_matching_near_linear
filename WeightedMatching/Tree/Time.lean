import WeightedMatching.Tree.ScoreTime
import WeightedMatching.Tree.Correct

/-!
# The two queries at the bottom of the recursion

A single execution sorts the arcs and fits one price and up to one
fundamental direction per arc. The time bound uses both input lengths.
-/
namespace WM.Tree
open Machine Machine.Code

variable {W : Type}
def size (I : KernelIn W) := I.1.length + I.2.length + 1

namespace P
variable [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

theorem result_time (I : KernelIn W) (v : List ℕ) (t : Records W) :
    result.time ((I,v),t) ≤ (68*t.length+155)*I.1.length+
      (123+testBound I v)*I.1.length+65 := by
  have h := measure_time I.1 t true
  have k := directions_time I v
  unfold result
  scalar_time
  omega

theorem sorted_time (I : KernelIn W) : sortedKernel.time I ≤ 1500*(size I)^3 := by
  have h := keys_time I
  have k := build_time I.1 (K.keys I) none
  have j := result_time I (K.keys I) (K.build I.1 (K.keys I) none)
  rw [build_length] at j
  unfold sortedKernel
  scalar_time
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left h _) _)
    (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.add_le_add_right (Nat.add_le_add_left k _) _) _) _) j) _)) _)
  simp only [testBound,keys_length,size]
  ring_nf
  omega

theorem sort_time (l : List (Arc W)) :
    sort.time l ≤ 98*l.length*l.length+56*l.length+7 := by
  unfold sort
  exact insertion_le (r := fun a b : Arc W => b.2 ≤ a.2) cmp (k := 13)
    (by intro x; unfold cmp; scalar_time; omega) l

theorem solve_time (I : KernelIn W) : solve.time I ≤ 1600*(size I)^3 := by
  have hs := sort_time I.1
  have hk := sorted_time (K.sort I.1,I.2)
  have he : size (K.sort I.1,I.2) = size I := by simp [size,K.sort]
  rw [he] at hk
  unfold solve
  scalar_time
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hs _) _) _) _) hk) _)
  unfold size
  ring_nf
  omega

end P

noncomputable section

end
end WM.Tree
