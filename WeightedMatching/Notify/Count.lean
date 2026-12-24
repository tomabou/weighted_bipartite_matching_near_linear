import WeightedMatching.Notify.Lists
namespace WM.Notify
open Route.Refine Finset Machine Machine.Code
open Layer (Base)
open Canopy (Stack note)
open Atlas (addr)
noncomputable section

variable {B : Base} {h n : ℕ} {x : Stack}

theorem shifted (h : ℕ) (x : Stack) :
    ∑ i ∈ range h, (moved h x i).length ≤ ∑ i ∈ range h, (note x i).2.2.length := by
  let f := fun i => if i<h then (note x i).2.2.length else 0
  have he : ∑ i ∈ range h, f i=∑ i ∈ range h, (note x i).2.2.length :=
    sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
  have hm (i : ℕ) : (moved h x i).length=f (i+1) := by
    by_cases hi : i+1<h <;> simp [moved,hi,f]
  have ht := sum_range_succ' f h
  rw [sum_range_succ,he,show f h=0 from if_neg (lt_irrefl _)] at ht
  simp_rw [hm]; omega
theorem count (h n : ℕ) (f : ℕ → List ℕ) :
    (collect h n f).length=∑ i ∈ range h, (f i).length := by
  rw [collect,List.length_flatMap,← tab_sum]
  simp [tab]
theorem sparse_count (h n : ℕ) (x : Stack) :
    (collect h n (sparse h n x)).length ≤ Canopy.small h x := by
  simp only [count,sparse,upper,List.length_append,List.length_map,sum_add_distrib,
    Canopy.small,Track.small]
  exact Nat.add_le_add_left (shifted h x) _
theorem dense_count (B : Base) (h n : ℕ) (x : Stack) :
    (collect h n (dense h n x)).length ≤ Canopy.size B h x := by
  simp only [count,dense,List.length_append,sum_add_distrib]
  have hh := sparse_count h n x; rw [count] at hh
  rw [Canopy.size,show (fun i => Track.size B (note x i))=
      fun i => Track.localSize B (note x i)+Track.small (note x i) from rfl,sum_add_distrib]
  exact Nat.add_le_add (sum_le_sum fun _ _ => Nat.le_add_left ..) hh

theorem bill_map (m : Route.Cut.Mass) (l : List ℕ) (f : ℕ → List ℕ) :
    Save.bill m (l.flatMap f)=(l.map fun i => Save.bill m (f i)).sum := by
  induction l <;> simp_all
theorem leaves_count (B : Base) (h : ℕ) (x : Stack) :
    Save.bill (Partition.weight B) (leaves h x) ≤ Canopy.size B h x := by
  rw [leaves,bill_map,← show ∀ f : ℕ → ℕ, tab h f=(List.range h).map f from fun _ => rfl,tab_sum]
  apply sum_le_sum; intro i _
  unfold Track.size Track.localSize; omega
theorem small_le (B : Base) (h : ℕ) (x : Stack) :
    Canopy.small h x ≤ Canopy.size B h x := sum_le_sum fun _ _ => Nat.le_add_left ..

theorem Data.count (h₀ : Data B n h x) : cost B (build h n x) ≤ 3*Canopy.size B h x := by
  have hl := h₀.sparse.length.trans ((sparse_count ..).trans (small_le B h x))
  have hd := h₀.dense.length.trans (dense_count B h n x)
  have := leaves_count B h x
  simp only [cost,build,links,localIDs]; omega

end
end WM.Notify
