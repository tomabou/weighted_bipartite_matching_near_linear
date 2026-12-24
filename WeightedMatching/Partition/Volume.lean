import WeightedMatching.Partition.Change
namespace WM.Partition
open Route.Refine Route.Cut Finset
open Route (Verts)
open Layer (Base SetE Arc)
open Save (bill onList)
noncomputable section

def weight (B : Base) : Mass := fun v => 1+Layer.degree B.E Layer.ones id v
theorem positive (B : Base) : Save.positive (weight B) := fun _ => Nat.le_add_right _ _
theorem volume_eq (B : Base) (S : Verts) :
    volume (weight B) S=S.card+volume (Layer.degree B.E Layer.ones id) S := by
  simp [volume,weight,sum_add_distrib]
theorem total (B : Base) : volume (weight B) B.X=B.X.card+2*B.E.card := by
  have he := Layer.degree_sum (B := B) (show B.E ⊆ B.E from Subset.rfl) id Layer.ones
  rw [volume_eq]
  congr 1; simpa [names,Layer.mass,Layer.ones] using he

variable {B : Base} {n : ℕ} {H : SetE} {t : Layer.Index} {w : List ℕ}
structure Visit (B : Base) (n : ℕ) (t : Layer.Index) (w : List ℕ) : Prop where
  exact : (Layer.select n t w).1=bill (weight B) w
  input : w.length ≤ bill (weight B) w
  output : (Layer.select n t w).2.length ≤ bill (weight B) w
  time : Layer.P.select.time (n,t,w) ≤ 800*(n+1)*(bill (weight B) w+1)
  raw : (Layer.raw n t w).length ≤ bill (weight B) w

theorem visit (h : Layer.Current B n H t) (hw : w.toFinset ⊆ B.X) : Visit B n t w := by
  have he : w.length+(Layer.raw n t w).length=bill (weight B) w := by
    induction w with
    | nil => rfl
    | cons v w ih =>
      simp only [List.toFinset_cons,insert_subset_iff] at hw
      simp only [Layer.raw,List.flatMap_cons,List.length_append,List.length_cons,h.degree _ hw.1,
        Save.bill_cons,weight]
      have := ih hw.2; unfold Layer.raw at this; omega
  have hb : Trie.Bounded n Layer.key (Layer.raw n t w) :=
    fun _ he => h.edges _ (Layer.mem_touch.mp ((h.mem_raw hw _).mp he)).1
  have ht := Layer.P.select_time h hw
  change _ ≤ 800*(n+1)*(w.length+(Layer.raw n t w).length+1) at ht
  rw [he] at ht
  refine ⟨he,Save.bill_length (positive _) _,?_,ht,by omega⟩
  exact (List.length_filter_le ..).trans ((Trie.unique_sub hb).length_le.trans
    ((Nat.le_add_left ..).trans he.le))

end
end WM.Partition
