import WeightedMatching.Partition.Tax
namespace WM.Partition
open Route.Refine Route.Cut Finset Machine Machine.Code
open Trie (T put lookup)
open Route (Verts)
open Layer (Base SetE Arc)
noncomputable section

abbrev Mask := T Bool
def seen (n : ℕ) (z : Mask) (i : ℕ) := lookup n z i false
def light (n : ℕ) (z : Mask) (i : ℕ) := put n z (i,true)
def select (n : ℕ) (z : Mask) (l : List ℕ) := l.filter (seen n z)
def Knows (X : Verts) (n : ℕ) (Z : Verts) (z : Mask) :=
  ∀ i ∈ X, seen n z i ↔ i ∈ Z

abbrev Config := (ℕ × Layer.Index) × Mask × Save.Gains
def config (n : ℕ) (t : Layer.Index) (z : Mask) (g : Save.Gains) : Config := ((n,t),z,g)

structure Info (B : Base) (H : SetE) (n : ℕ) (Z : Verts) (a : Config) : Prop where
  bits : a.1.1=n
  sub : Z ⊆ B.X
  marks : Knows B.X n Z a.2.1
  index : Layer.Current B n H a.1.2

variable {X Z : Verts} {z : Mask} {n i j : ℕ} {w : List ℕ}
theorem knows_empty (X : Verts) (n : ℕ) : Knows X n ∅ .empty := by simp [Knows,seen,lookup]
theorem Knows.light (h : Knows X n Z z) (hf : Route.Tally.Fit n X) (hv : i ∈ X) :
    Knows X n (insert i Z) (Partition.light n z i) := by
  intro j hj
  have hh := h _ hj
  unfold seen at *
  rw [Partition.light,Route.Panel.lookup_put _ _ _ (hf _ hv) (hf _ hj)]
  by_cases he : j=i <;> simp [he,hh]
theorem Knows.select (h : Knows X n Z z) (hn : w.Nodup) (hw : w.toFinset ⊆ X) :
    Save.Marked Z w (Partition.select n z w) := by
  refine ⟨hn.filter _,?_⟩
  ext v
  simp only [Partition.select,List.mem_toFinset,List.mem_filter,mem_inter]
  exact and_congr_right fun hv => h v (hw (List.mem_toFinset.mpr hv))
theorem marked_length {m} (ha : Save.Marked Z w m) : m.length=(w.toFinset ∩ Z).card :=
  (List.toFinset_card_of_nodup ha.1).symm.trans (congrArg card ha.2)

namespace P
def seen : Code ℝ (fun u : ℕ × Mask × ℕ => Partition.seen u.1 u.2.1 u.2.2) :=
  Trie.P.get.binary (atom (.flag false)) .getD
def light : Code ℝ (fun u : ℕ × Mask × ℕ => Partition.light u.1 u.2.1 u.2.2) :=
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.pair (atom (.flag true))))).seq Trie.P.store
def select : Code ℝ (fun u : ℕ × Mask × List ℕ => Partition.select u.1 u.2.1 u.2.2) :=
  arg.snd.snd.filter ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq seen)
theorem seen_time (n : ℕ) (z : Mask) (i : ℕ) : seen.time (n,z,i) ≤ 151*n+46 := by
  have := Trie.P.get_time (W:=ℝ) n i z; unfold seen; scalar_time; omega
theorem light_time (n : ℕ) (z : Mask) (i : ℕ) : light.time (n,z,i) ≤ 231*n+130 := by
  have := Trie.P.store_time n z i true; unfold light; scalar_time; omega
theorem select_time (n : ℕ) (z : Mask) (w : List ℕ) :
    select.time (n,z,w) ≤ 160*(n+1)*w.length+20 := by
  apply le_trans (filter_le _ _ _ (151*n+68) ?_)
  · scalar_time; ring_nf; omega
  · intro v _; have := seen_time n z v; scalar_time; omega
end P
end
end WM.Partition
