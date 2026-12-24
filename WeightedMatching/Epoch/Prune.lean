import WeightedMatching.Epoch.Active
namespace WM.Epoch
open Machine Machine.Code Finset
open Layer (Arc SetE key)
open Oracle (Arcs Lists)
noncomputable section

def prune (n : ℕ) (l q : Arcs) :=
  let t := Trie.mask n (q.map key)
  l.filter fun e => !Trie.member n t (key e)

variable {n k : ℕ} {E : SetE} {l q : Arcs}
theorem pruned (h : Atlas.Regular n k E) (hl : Lists E l) (hs : q.toFinset ⊆ E) :
    Lists (E \ q.toFinset) (prune n l q) := by
  have hf : Trie.Fits n (q.map key) := by
    intro i hi; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    exact (h.data _ (hs (List.mem_toFinset.mpr he))).short
  refine ⟨hl.unique.filter _,?_⟩
  ext e
  simp only [prune,List.mem_toFinset,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,
    hl.mem,mem_sdiff]
  apply and_congr_right; intro he
  rw [Trie.member_mask hf (h.data _ he).short]
  apply not_congr
  exact ⟨fun hm => by
    obtain ⟨a,ha,hh⟩ := List.mem_map.mp hm
    exact (h.keys _ (hs (List.mem_toFinset.mpr ha)) _ he hh) ▸ ha,List.mem_map_of_mem⟩

namespace P
def keys : Code ℝ (fun a : Arcs => a.map key) := arg.map arg.snd.fst.fst
def keep : Code ℝ (fun a : (ℕ × Trie.Mask) × Arcs =>
    a.2.filter fun e => !Trie.member a.1.1 a.1.2 (key e)) :=
  arg.snd.filter (((arg.fst.fst.fst.pair (arg.fst.fst.snd.pair arg.snd.fst.fst)).seq
    Trie.P.member).unary .negB)
def prune : Code ℝ (fun a : ℕ × Arcs × Arcs => Epoch.prune a.1 a.2.1 a.2.2) :=
  let m := (arg.fst.pair (arg.snd.snd.seq keys)).seq Trie.P.mask
  ((arg.fst.pair m).pair arg.snd.fst).seq keep
theorem keys_time (l : Arcs) : keys.time l ≤ 56*l.length+10 := by
  unfold keys; apply le_trans (map_le _ _ _ 10 (by intros; scalar_time; omega)); scalar_time; omega
theorem keep_time (n : ℕ) (m : Trie.Mask) (l : Arcs) :
    keep.time ((n,m),l) ≤ 260*(n+1)*l.length+20 := by
  unfold keep; apply le_trans (filter_le _ _ _ (151*n+90) ?_)
  · scalar_time; ring_nf; omega
  · intro e _; have := Trie.P.member_time n m e.1.1; scalar_time; omega
theorem prune_time (n : ℕ) (l q : Arcs) :
    prune.time (n,l,q) ≤ 500*(n+1)*(l.length+q.length+1) := by
  have := keys_time q
  have hh := Trie.P.mask_time n (q.map key)
  rw [List.length_map] at hh
  have := keep_time n (Trie.mask n (q.map key)) l
  unfold prune; scalar_time; ring_nf at *; omega
end P
end
end WM.Epoch
