import WeightedMatching.Greedy.PeelCode

namespace WM.Route.Greedy.P
open Machine Machine.Code Cut Trie
noncomputable section

variable {x : Area} {u : List ℕ} {q : Report} {D k : ℕ}

theorem scan_time (hq : Maximal x q) (t : Mask) :
    Scan.P.both.time (Greedy.area x t q) ≤
      2000*(x.1.1+1)*(x.2.1.length+x.2.2.length+1)*(x.1.2.2+1) := by
  apply le_trans (Scan.P.both_time _)
  unfold Scan.scale Greedy.area Scan.pack
  dsimp only; rw [hq.1,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)) _))

theorem scan_length (x : Area) (t : Mask) (q : Report) :
    (Scan.both (Greedy.area x t q)).length ≤ x.2.1.length :=
  (List.length_filter_le _ _).trans (List.length_filter_le _ _)

theorem select_time (hq : Maximal x q) (u : List ℕ) (t : Mask) :
    select.time ((x,u,q),t) ≤
      2600*(x.1.1+1)*(x.2.1.length+x.2.2.length+1)*(x.1.2.2+1) := by
  have := scan_time hq t
  have := scan_length x t q
  have := area_time x u q t
  have := alive_time x u q t
  have := Nat.mul_le_mul_left (151*x.1.1+125) (hq.legal.size.trans (List.toFinset_card_le x.2.1))
  rw [select,time_branch]
  split
  · apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (append_le _ _ _) _) _)
    scalar_time; ring_nf at *; omega
  · scalar_time; ring_nf at *; omega

theorem stop_time (x : Area) (u : List ℕ) (q : Report) :
    stop.time (x,u,q) ≤ 15*x.2.1.length+15*u.length+80 := by
  have := len_le (W := ℝ) arg.fst.snd.fst (x,u,q)
  have := len_le (W := ℝ) arg.snd.fst (x,u,q)
  unfold stop
  simp only [arg,fst,snd,binary,time_seq,time_pair,time_atom,WM.Machine.Op.steps,nat_time] at *
  omega

theorem step_time (hq : Maximal x q) (h : Steady x u) :
    step.time (x,u,q) ≤
      3100*(x.1.1+1)*(x.2.1.length+x.2.2.length+1)*(x.1.2.2+1) := by
  have := select_time hq u (mask x.1.1 u)
  have := stop_time x u q
  have := Trie.P.mask_time x.1.1 u
  have := Nat.mul_le_mul_left (382*x.1.1+241) h.length
  unfold step; scalar_time; split <;> ring_nf at * <;> omega

theorem peel_time {w : Reports} (g : Ground x D k) (hw : ∀ q ∈ w, Maximal x q) :
    peel.time (x,w) ≤
      3200*(x.1.1+1)*(x.2.1.length+x.2.2.length+1)*(x.1.2.2+1)*(w.length+1) := by
  apply le_trans (scan_inv _ _ _ _
    (3100*(x.1.1+1)*(x.2.1.length+x.2.2.length+1)*(x.1.2.2+1)+12)
    (fun _ t => Steady x t) (Greedy.empty x) ?_)
  · scalar_time; ring_nf; omega
  · intro q hq _ _ u hu
    refine ⟨?_,(step_spec g hu (hw q hq)).1⟩
    have := step_time (hw q hq) hu
    scalar_time; omega

end
end WM.Route.Greedy.P
