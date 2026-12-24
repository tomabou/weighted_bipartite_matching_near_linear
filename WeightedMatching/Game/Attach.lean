import WeightedMatching.Game.SliceTime

namespace WM.Route.Game
open Greedy (Pair)
open Finset

def lastPair (w : List ℕ) (n : ℕ) : Pair :=
  (w.drop n,(w.take n).take (w.length-n))

variable {w : List ℕ} {n : ℕ} {l : Links} {ws : Blocks} {S : Verts}
  {a : Arena} {r : Greedy.Requests}

theorem one_zero (h : equal ws 1) (S : Verts) : total ws S = 0 := by
  induction ws with
  | nil => rfl
  | cons u t ih =>
    have ha := count_sub u.toFinset S
    have hl : u.toFinset.card ≤ 1 := (List.toFinset_card_le _).trans (h _ List.mem_cons_self).le
    have hh : side u.toFinset S = 0 := by unfold side; omega
    change side u.toFinset S+total t S = 0
    rw [hh,zero_add]; exact ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))

theorem part_mem (w : List ℕ) (n : ℕ) :
    (w.take n).toFinset ⊆ w.toFinset ∧ (w.drop n).toFinset ⊆ w.toFinset :=
  ⟨fun _ h => List.mem_toFinset.mpr (List.take_subset _ _ (List.mem_toFinset.mp h)),
    fun _ h => List.mem_toFinset.mpr ((List.drop_sublist _ _).subset (List.mem_toFinset.mp h))⟩

theorem last_inside (w : List ℕ) (n : ℕ) :
    (Greedy.items [lastPair w n]).toFinset ⊆ w.toFinset := by
  have hh := part_mem w n
  simp only [Greedy.items,List.flatMap_cons,List.flatMap_nil,List.append_nil,lastPair,
    List.toFinset_append]
  exact union_subset hh.2 ((part_mem _ _).1.trans hh.1)

theorem last_split (h : w.Nodup) (hn : w.length ≤ 2*n) :
    Split ((lastPair w n).1++(lastPair w n).2).toFinset (lastPair w n) := by
  refine ⟨?_,?_,rfl⟩
  · simp only [lastPair,List.length_drop,List.length_take]; omega
  · have ht : (w.take n ++ w.drop n).Nodup := by rw [List.take_append_drop]; exact h
    have hs := List.perm_append_comm.nodup_iff.mp ht
    exact ((List.Sublist.refl _).append (List.take_sublist _ _)).nodup hs

theorem last_fair (h : w.Nodup) (hn : w.length ≤ 2*n) :
    Fair w.toFinset [lastPair w n] := by
  have hs := last_split h hn
  exact ⟨by simpa only [List.mem_singleton,forall_eq] using hs.same,
    by simpa only [Greedy.items,List.flatMap_cons,List.flatMap_nil,List.append_nil] using hs.nodup,
    last_inside _ _⟩

theorem last_value (h : w.Nodup) (hn : w.length ≤ 2*n) (hr : Response (lastPair w n) l)
    (S : Verts) :
    count w.toFinset S ≤ 2*count (w.take n).toFinset S + cost l S := by
  have ht : (w.take n ++ w.drop n).Nodup := by rw [List.take_append_drop]; exact h
  have hd : Disjoint (w.take n).toFinset (w.drop n).toFinset := disjoint_left.mpr fun v hv hu =>
    (List.nodup_append.mp ht).2.2 v (List.mem_toFinset.mp hv) v (List.mem_toFinset.mp hu) rfl
  have he := count_union hd S
  rw [← List.toFinset_append,List.take_append_drop] at he
  have hm := (hr.gap (last_split h hn) S).1
  have hc := count_mono (part_mem (w.take n) (w.length-n)).1 S
  unfold lastPair at hm
  dsimp only at hm
  omega

theorem last_side (h : w.Nodup) (hn : w.length ≤ 2*n) (hr : Response (lastPair w n) l)
    (S : Verts) :
    side w.toFinset S ≤ 2*side (w.take n).toFinset S + cost l S := by
  have ha := last_value h hn hr S
  have hb := last_value h hn hr (w.toFinset \ S)
  have hi : Inside w.toFinset l := by
    intro e he
    have hh := hr.mem he
    exact ⟨(part_mem _ _).2 (List.mem_toFinset.mpr hh.1),
      (part_mem _ _).1 ((part_mem _ _).1 (List.mem_toFinset.mpr hh.2))⟩
  rw [count_compl Subset.rfl,count_compl (part_mem _ _).1,cost_compl hi] at hb
  unfold side; omega

theorem last_charge (h : w.Nodup) (hn : w.length ≤ 2*n)
    (hr : Filled a [lastPair w n] r) (S : Verts) :
    side w.toFinset S ≤ 2*side (w.take n).toFinset S + charge a (Greedy.all r) S := by
  have hh : Response (lastPair w n) (answers r).flatten := by
    have hi : ∀ l : List Links, List.Forall₂ Response [lastPair w n] l →
        Response (lastPair w n) l.flatten := by
      intro l hl
      cases hl with
      | cons hp ht => cases ht; simpa using hp
    exact hi _ hr.response
  exact (last_side h hn hh _).trans (Nat.add_le_add_left (hr.total _) _)

theorem log_two {n k : ℕ} (h : 0 < n) (hk : n < 2^k) :
    n.log2 < k ∧ 2^n.log2 ≤ n ∧ n < 2*(2^n.log2) :=
  ⟨(Nat.log2_lt h.ne').mpr hk,(Nat.le_log2 h.ne').mp le_rfl,
    by rw [← pow_succ']; exact (Nat.log2_lt h.ne').mp (Nat.lt_succ_self _)⟩

end WM.Route.Game
