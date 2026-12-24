import WeightedMatching.Registry.Index
namespace WM.Registry
open Finset
open Layer (Arc SetE key)
open Oracle (Lists Arcs)
noncomputable section
variable {t : Book} {E H : SetE} {e : Arc} {n i : ℕ}
theorem Valid.item (h : Valid n E H t) (hi : i<2^n) (he : e ∈ Registry.item n t i) :
    e ∈ E ∧ key e=i := by
  rw [Registry.item] at he
  cases hh : Trie.get n t.2 i with
  | none => rw [hh] at he; contradiction
  | some a =>
    simp only [hh,Option.elim,List.mem_singleton] at he
    exact he.symm ▸ h.back _ hi _ hh
theorem Valid.read (h : Valid n E H t) : Lists E (Registry.read n t) := by
  have hb : Trie.Bounded n id t.1 := h.fit
  have hh (i : ℕ) := Trie.mem_unique hb (fun _ _ _ _ he => he) i
  rw [Registry.read]; constructor
  · refine List.nodup_flatMap.mpr ⟨?_,(Trie.nodup hb).imp_of_mem ?_⟩
    · intro i _; rw [Registry.item]; cases Trie.get n t.2 i <;> simp
    · intro i j hi hj hn
      refine List.disjoint_left.mpr fun e hm ht => hn ?_
      have he := h.item (h.fit _ ((hh i).mp hi)) hm
      have hf := h.item (h.fit _ ((hh j).mp hj)) ht
      exact he.2.symm.trans hf.2
  · ext e; rw [List.mem_toFinset,List.mem_flatMap]
    constructor
    · rintro ⟨i,hi,he⟩; exact (h.item (h.fit _ ((hh i).mp hi)) he).1
    · intro he; refine ⟨key e,(hh _).mpr (h.haveKey _ he),?_⟩
      simp [Registry.item,h.entry _ he]
end
end WM.Registry
