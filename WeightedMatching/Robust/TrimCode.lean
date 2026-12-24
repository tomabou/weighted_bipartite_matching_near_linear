import WeightedMatching.Robust.Trim

namespace WM.Robust.Compress.P
open Machine Machine.Code Trie
noncomputable section

def entries : Code ℝ (fun x : ℕ × List ℕ × T ℝ => Compress.entries x.1 x.2.1 x.2.2) :=
  arg.snd.fst.map (arg.snd.pair
    ((arg.fst.fst.pair (arg.fst.snd.snd.pair arg.snd)).seq Trie.P.price))

def sorted : Code ℝ (fun x : ℕ × List ℕ × T ℝ =>
    Sorting.sort order x.1 (Compress.entries x.1 x.2.1 x.2.2)) :=
  (arg.fst.pair entries).seq (Sorting.program (arg.fst.snd.binary arg.snd.snd .le))

abbrev Input := ℕ × ℝ × List ℕ × T ℝ
abbrev Step := Input × State × Entry

def change : Code ℝ (fun x : Step => Compress.change x.1.2.1 x.2.1 x.2.2) :=
  arg.snd.fst.snd.fst.binary
    (caseOpt arg.snd.fst.fst (atom .zero)
      ((arg.fst.fst.snd.fst.pair (arg.fst.snd.snd.snd.binary arg.snd .minus)).seq minW)) .plus

def update : Code ℝ (fun x : Step => Compress.update x.1.1 x.1.2.1 x.2.1 x.2.2) :=
  change.extend ((arg.fst.snd.snd.snd.unary .some).pair
    (arg.snd.pair ((arg.fst.fst.fst.pair (arg.fst.snd.fst.snd.snd.pair
      (arg.fst.snd.snd.fst.pair (arg.snd.unary .some)))).seq Trie.P.write)))

def trim : Code ℝ (fun x : Input => Compress.trim x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  (scan ((arg.fst.pair arg.snd.snd).seq sorted)
    ((atom .none).pair ((atom .zero).pair (atom .empty))) update).snd.snd

theorem entries_time (n : ℕ) (l : List ℕ) (p : T ℝ) :
    entries.time (n,l,p) ≤ (151*n+120)*l.length+11 := by
  unfold entries
  apply le_trans (map_le _ _ _ (151*n+77) ?_)
  · scalar_time; rw [show 43+(151*n+77) = 151*n+120 by omega]; omega
  · intro i _
    have := Trie.P.price_time n p i
    scalar_time; omega

theorem sorted_time (n : ℕ) (l : List ℕ) (p : T ℝ) :
    sorted.time (n,l,p) ≤ 530*(n+1)*(l.length+1) := by
  have := entries_time n l p
  unfold sorted
  rw [time_seq,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Sorting.time _ (k := 13) (by intros; scalar_time; omega) _ _) _) _)
  rw [Compress.entries,List.length_map]
  scalar_time; ring_nf at *; omega

theorem change_time (x : Step) : change.time x ≤ 63 := by
  unfold change
  scalar_time
  simp only [minW_time]
  cases x.2.1.1 <;> simp only [Option.elim_none,Option.elim_some] <;> omega

theorem update_time (x : Step) : update.time x ≤ 231*x.1.1+195 := by
  have hc := change_time x
  have hw := Trie.P.write_time (W := ℝ) x.1.1 x.2.2.1 x.2.1.2.2 (some (Compress.change x.1.2.1 x.2.1 x.2.2))
  unfold update
  scalar_time; omega

theorem trim_time (n : ℕ) (θ : ℝ) (l : List ℕ) (p : T ℝ) (h : l.length ≤ 2^n) :
    trim.time (n,θ,l,p) ≤ 800*(n+1)*(l.length+1) := by
  have hs := sorted_time n l p
  have he := (Sorting.spec order (Sorting.byKey Prod.snd)
    (show (Compress.entries n l p).length ≤ 2^n by simpa [Compress.entries])).1.length_eq
  rw [show (Compress.entries n l p).length = l.length from List.length_map _] at he
  unfold trim
  rw [snd,snd,time_seq,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (scan_le _ _ _ _ (231*n+195)
      (fun _ _ _ => update_time _)) _) _) _) _)
  scalar_time; rw [he]; ring_nf at hs ⊢; omega

end
end WM.Robust.Compress.P
