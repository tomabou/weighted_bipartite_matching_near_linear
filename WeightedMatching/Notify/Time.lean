import WeightedMatching.Notify.Programs
namespace WM.Notify.P
open Route.Refine Machine Machine.Code
open Layer (Base)
open Canopy (Stack note state)
open Atlas (addr)
noncomputable section

variable {f : Item → List ℕ}
def Fast (p : Code ℝ f) :=
  ∀ (a : Input) (i : ℕ), p.time (a,i) ≤ 310*(a.1.2+i+1)*(f (a,i)).length+45*i+500
theorem leaves_time (a : Input) :
    leaves.time a ≤ 300*(a.1.1+1)^2+38*(Notify.leaves a.1.1 a.2).length := by
  have := heights_time a
  apply le_trans (flatMap_pay _ _ _ (15*a.1.1+130) 0 ?_)
  · rw [List.length_range]; unfold Notify.leaves; ring_nf; omega
  · intro i hi
    have := List.mem_range.mp hi; have := row_time a i; scalar_time; omega
theorem collect_time (p : Code ℝ f) (h : Fast p) (a : Input) :
    (collect p).time a ≤ 650*(a.1.1+1)^2+
      600*(a.1.1+a.1.2+1)*(Notify.collect a.1.1 a.1.2 fun i => f (a,i)).length := by
  have := heights_time a
  apply le_trans (flatMap_pay _ _ _ (45*a.1.1+510) (530*(a.1.1+a.1.2+1)) ?_)
  · rw [List.length_range]; unfold Notify.collect; ring_nf; omega
  · intro i hi
    have hh := List.mem_range.mp hi
    have := h a i
    have := Nat.mul_le_mul_right (f (a,i)).length hh.le
    apply le_trans (map_le _ _ _ (22*a.1.2+80) (fun j _ => node_time a i j))
    rw [List.length_map]; ring_nf at *; omega
theorem groups_time (p : Code ℝ f) (h : Fast p) (a : Input) :
    (groups p).time a ≤ 750*(a.1.1+1)^2+
      2400*(a.1.1+a.1.2+1)*(Notify.collect a.1.1 a.1.2 fun i => f (a,i)).length := by
  have := collect_time p h a
  have := Trie.P.unique_time arg (c:=1) (fun _ => le_rfl) (Atlas.next a.1.2)
    (Notify.collect a.1.1 a.1.2 fun i => f (a,i))
  unfold groups Atlas.P.next; scalar_time; rw [nat_time]
  unfold Atlas.next arg at *; ring_nf at *; omega
theorem build_time (B : Base) (h n : ℕ) (x : Stack) :
    build.time ((h,n),x) ≤ 5000*(h+n+1)*(Canopy.size B h x+h+1) := by
  have hs := groups_time sparse (fun a i => by have := sparse_time a i; dsimp only; omega) ((h,n),x)
  have hd := groups_time dense dense_time ((h,n),x)
  have hv := leaves_time ((h,n),x)
  have := (Save.bill_length (Partition.positive B) (Notify.leaves h x)).trans (leaves_count B h x)
  have hu := Nat.mul_le_mul_left (2400*(h+n+1)) ((sparse_count h n x).trans (small_le B h x))
  have hh := Nat.mul_le_mul_left (2400*(h+n+1)) (dense_count B h n x)
  unfold build; scalar_time; dsimp only at hs hd hv; ring_nf at hs hd hv hu hh ⊢; omega

end
end WM.Notify.P
