import WeightedMatching.Journal.Programs
namespace WM.Route.Journal
open Machine Machine.Code Trie
noncomputable section

namespace P
theorem row_time (n : ℕ) (j : Log) (e : Edge) : row.time (n,j,e) ≤ 151*n+68 := by
  have := Trie.P.bucket_time n j.2 e.1
  unfold row; scalar_time; omega

theorem active_time (n : ℕ) (j : Log) (e : Edge) :
    active.time (n,j,e) ≤ (151*n+140)*(Journal.row n j e).length+151*n+75 := by
  have := row_time n j e
  apply le_trans (filter_le _ _ _ (151*n+91) ?_)
  · ring_nf at *; omega
  · intro a _
    have := Trie.P.get_time (W := ℝ) n a.1 j.1.2
    scalar_time; omega

theorem read_time (n : ℕ) (j : Log) (e : Edge) :
    read.time (n,j,e) ≤ (533*n+361)*(Journal.row n j e).length+151*n+95 := by
  have := active_time n j e
  have hl : (Journal.active n j e).length ≤ (Journal.row n j e).length :=
    List.length_filter_le _ _
  have := Nat.mul_le_mul_left (382*n+215+2*3) hl
  have := Trie.P.unique_time arg.fst (c := 3) (by intro; scalar_time; omega) n (Journal.active n j e)
  unfold read
  simp only [arg,fst,time_atom,WM.Machine.Op.steps,time_seq,time_pair] at *
  ring_nf at *; omega

theorem pay_time (l : List Tag) : pay.time l ≤ 140*l.length+20 := by
  apply le_trans (append_le _ _ _)
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (map_le _ _ _ 7 ?_) (map_le _ _ _ 7 ?_)) _) _)
  · rw [List.length_map]; scalar_time; omega
  all_goals intros; scalar_time; omega

theorem cancel_time (n : ℕ) (j : Log) (l : List Tag) :
    cancel.time ((n,j),l) ≤ (231*n+112)*l.length+32 := by
  rw [cancel,time_pair,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (scan_le _ _ _ _ (231*n+106) ?_) _) _) _) _)
  · scalar_time; ring_nf; omega
  · intro t _ u
    have := Trie.P.write_time (W := ℝ) n t.1 u (some true)
    scalar_time; omega
end P

theorem Valid.withdraw_time {n c : ℕ} {E : Edges} {l : Paths} {j : Log} {e : Edge}
    (h : Valid n E c j l) (hn : j.1.1 ≤ 2^n) (he : e ∈ E) :
    P.withdraw.time (n,j,e) ≤ 800*(n+1)*(c+1) := by
  have hr := h.size _ he
  have hl : (read n j e).length ≤ c :=
    (unique_sub (h.active_bounded hn he)).length_le.trans ((List.length_filter_le _ _).trans hr)
  have := P.read_time n j e
  have := P.pay_time (read n j e)
  have := P.cancel_time n j (read n j e)
  have := Nat.mul_le_mul_left n hl
  have := Nat.mul_le_mul_left n hr
  unfold P.withdraw; scalar_time; ring_nf at *; omega

end
end WM.Route.Journal
