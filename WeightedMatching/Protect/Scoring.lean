import WeightedMatching.Protect.Correct

namespace WM.Protect.P
open Scale Robust Lift Expansion Machine Machine.Code Trie Tree
noncomputable section

def sumCost : Code ℝ Protect.sumCost :=
  (scan arg (atom .zero) (arg.snd.fst.binary
    (arg.snd.snd.snd.snd.binary (arg.snd.snd.fst.seq absW) .times) .plus)).castFun
    (fun x => by simp only [Protect.sumCost,List.sum_eq_foldl,List.foldl_map])

def retag : Code ℝ (fun x : (ℕ × Trie.T ℝ) × Label => Protect.retag x.1.1 x.1.2 x.2) :=
  (arg.snd.fst.binary ((arg.fst.pair arg.snd.snd).seq diff) .minus).pair arg.snd.snd

def limit : Code ℝ (fun x : ℝ × Label => Protect.limit x.1 x.2) :=
  (atom .one).binary ((arg.snd.snd.snd.binary arg.fst (.quotient (div_zero (G₀ := ℝ)))).binary
    (arg.snd.fst.seq absW) .times) .le

abbrev Arg := ℕ × ℝ × Labels × Trie.T ℝ

def refresh : Code ℝ (fun x : Arg =>
    x.2.2.1.map (Protect.retag x.1 x.2.2.2)) :=
  arg.snd.snd.fst.map (((arg.fst.fst.pair arg.fst.snd.snd.snd).pair arg.snd).seq retag)

def measured : Code ℝ (fun x : ℝ × Labels =>
    ((x.2.filter (Protect.limit x.1)).map Prod.snd,
      Protect.sumCost (x.2.filter fun a => !(Protect.limit x.1 a)))) :=
  let c : Code ℝ (fun x : (ℝ × Labels) × Label => Protect.limit x.1.1 x.2) :=
    (arg.fst.fst.pair arg.snd).seq limit
  ((arg.snd.filter c).map arg.snd.snd).pair
    ((arg.snd.filter (c.unary .negB)).seq sumCost)

def score : Code ℝ (fun x : Arg => Protect.score x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  arg.snd.snd.snd.pair ((arg.snd.fst.pair refresh).seq measured)

def baseline : Code ℝ Protect.baseline := (atom .empty).pair ((atom .nil).pair sumCost)

theorem sumCost_time (l : Labels) : sumCost.time l ≤ 55*l.length+4 := by
  rw [sumCost,time_castFun]
  apply le_trans (scan_le _ _ _ _ 49 ?_)
  · scalar_time; omega
  · intro a _ t
    have := absW_time a.1
    scalar_time; omega

theorem retag_time (n : ℕ) (q : Trie.T ℝ) (a : Label) :
    retag.time ((n,q),a) ≤ 302*n+170 := by
  have := diff_time n q a.2
  unfold retag; scalar_time; omega

theorem limit_time (T : ℝ) (a : Label) : limit.time (T,a) ≤ 42 := by
  have := absW_time a.1
  unfold limit; scalar_time; omega

theorem refresh_time (x : Arg) : refresh.time x ≤ (302*x.1+240)*x.2.2.1.length+13 := by
  unfold refresh
  apply le_trans (map_le _ _ _ (302*x.1+197) ?_)
  · scalar_time; rw [show 43+(302*x.1+197) = 302*x.1+240 by omega]; omega
  · intro a _
    have := retag_time x.1 x.2.2.2 a
    scalar_time; omega

theorem measured_time (T : ℝ) (l : Labels) : measured.time (T,l) ≤ 320*l.length+30 := by
  unfold measured
  rw [time_pair,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (map_le _ _ _ 5 ?_)
    (Nat.add_le_add_right (Nat.add_le_add (filter_le _ _ _ 54 ?_) (sumCost_time _)) _)) _)
  · apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (filter_le _ _ _ 52 ?_) _) _) _) _)
    · have := List.length_filter_le (fun a => Protect.limit T a) l
      have := List.length_filter_le (fun a => !(Protect.limit T a)) l
      scalar_time; omega
    · intro a _
      have := limit_time T a
      scalar_time; omega
  · intros; scalar_time; omega
  · intro a _
    have := limit_time T a
    scalar_time; omega

theorem score_time (x : Arg) : score.time x ≤ 600*(x.1+1)*(x.2.2.1.length+1) := by
  have ht := refresh_time x
  unfold score
  have hm := measured_time x.2.1 (x.2.2.1.map (Protect.retag x.1 x.2.2.2))
  rw [List.length_map] at hm
  scalar_time; ring_nf at ht hm ⊢; omega

theorem baseline_time (l : Labels) : baseline.time l ≤ 55*l.length+8 := by
  have := sumCost_time l
  unfold baseline; scalar_time; omega

end
end WM.Protect.P
