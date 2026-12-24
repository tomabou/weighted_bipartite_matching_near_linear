import WeightedMatching.Game.Finish

namespace WM.Route.Game
open Trie Finset
open Greedy (Pair)

def fill (w a : List ℕ) (l : List ℕ) : Pair :=
  let j := w.length/2-a.length
  (a ++ l.take j,l.drop j)

def pad (n : ℕ) (w a : List ℕ) := fill w a (difference n w a)

structure Site (n k : ℕ) (w : List ℕ) : Prop where
  fit : Fits n w
  nodup : w.Nodup
  even : 2*(w.length/2) = w.length
  pos : 2 ≤ w.length
  limit : w.length < 2^k
  log : 2 ≤ k

structure Accepts (V : Verts) (a : List ℕ) : Prop where
  nodup : a.Nodup
  sub : a.toFinset ⊆ V
  half : 2*a.length ≤ V.card

variable {n k : ℕ} {w a : List ℕ} {V : Verts}

theorem Site.bounded (h : Site n k w) : Fit n w.toFinset :=
  fun _ hv => h.fit _ (List.mem_toFinset.mp hv)

theorem Site.card (h : Site n k w) : w.toFinset.card = w.length :=
  List.toFinset_card_of_nodup h.nodup

theorem Site.positive (h : Site n k w) : 0 < w.toFinset.card :=
  h.card ▸ (show 0 < w.length from lt_of_lt_of_le (by decide) h.pos)

theorem Site.small (h : Site n k w) : w.toFinset.card < 2^k := by rw [h.card]; exact h.limit

theorem Accepts.rest (h : Accepts w.toFinset a) (hw : Fits n w) :
    (difference n w a).toFinset = w.toFinset \ a.toFinset :=
  omit_eq hw (fun _ ha => hw _ (List.mem_toFinset.mp (h.sub (List.mem_toFinset.mpr ha))))

theorem Accepts.perm (h : Accepts w.toFinset a) (hf : Fits n w) (hn : w.Nodup) :
    (a ++ difference n w a).Perm w := by
  apply List.perm_of_nodup_nodup_toFinset_eq _ hn
  · rw [List.toFinset_append,h.rest hf,union_comm,sdiff_union_of_subset h.sub]
  · apply List.nodup_append.mpr
    refine ⟨h.nodup,hn.filter _,?_⟩
    intro i hi j hj he
    have hh := List.mem_toFinset.mpr hj
    rw [h.rest hf] at hh
    exact (mem_sdiff.mp hh).2 (he ▸ List.mem_toFinset.mpr hi)

theorem pad_correct (h : Site n k w) (ha : Accepts w.toFinset a) :
    Split w.toFinset (pad n w a) ∧ a.toFinset ⊆ (pad n w a).1.toFinset := by
  let l := difference n w a
  have hp := ha.perm h.fit h.nodup
  have he : (pad n w a).1 ++ (pad n w a).2 = a ++ l := by
    simp [pad,fill,List.append_assoc,l]
  refine ⟨⟨?_,by rw [he]; exact hp.nodup_iff.mpr h.nodup,
    by rw [he]; exact List.toFinset_eq_of_perm _ _ hp⟩,?_⟩
  · have hl := hp.length_eq
    rw [List.length_append] at hl
    have hh := ha.half
    rw [h.card] at hh
    have := h.even
    simp only [pad,fill,List.length_append,List.length_take,List.length_drop]
    omega
  · simp only [pad,fill,List.toFinset_append]; exact subset_union_left

end WM.Route.Game
