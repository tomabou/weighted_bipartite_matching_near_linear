import WeightedMatching.Greedy.CostBranch

namespace WM.Route.Greedy
open Machine Machine.Code

def effort (x : Area) (m : ℕ) :=
  (x.1.1+1)*(x.1.2.2+1)*(x.2.1.length+x.2.2.length+1)*(m+1)

namespace P
noncomputable section
variable {x : Area} {u : Result} {r : Requests} {o : Outcome} {D k z c : ℕ} {l : List Pair}

def Valid (x : Area) (r : Requests) (u : Result) :=
  Pass x.1.1 (x.1.2.2+x.1.2.2) x.2.1.toFinset x.2.2 r u

theorem peeling (g : Ground x D k) (h : Valid x r u) :
    peel.time (Greedy.leftover x u,u.2) ≤ 3200*effort x r.length := by
  have he : u.1.toFinset ⊆ x.2.2.toFinset := fun _ hm =>
    List.mem_toFinset.mpr (h.subset.subset (List.mem_toFinset.mp hm))
  have hu : Ground (Greedy.leftover x u) D k :=
    ⟨g.graph.sub h.subset,g.nodup,⟨g.range.degrees.sub (fun _ h => h) he,g.range.positive,
      g.range.ratio,g.range.bound,g.range.radius⟩⟩
  apply le_trans (peel_time hu h.offered)
  rw [← h.advance.length_eq]
  simp only [effort,Greedy.leftover]
  calc
    _ ≤ 3200*(x.1.1+1)*(x.2.1.length+x.2.2.length+1)*(x.1.2.2+1)*(r.length+1) := by
      have := h.subset.length_le; gcongr
    _ = _ := by ring

theorem check_time (g : Ground x D k) (h : Valid x r u) (z i j : ℕ) (a : Requests) :
    check.time (((((x,z),i),u),a),j) ≤ 3200*effort x r.length+310 := by
  have := peeling g h
  have := factor_time x
  rw [check]
  apply le_trans (branch_sum _ _ _ _)
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (branch_sum _ _ _ _) _) _)
  unfold leftover; scalar_time
  unfold Greedy.leftover at *
  omega

theorem size_cost (g : Ground x D k) (ha : Admissible x.2.1.toFinset r) :
    demand.time r ≤ 96*r.length+15*x.2.1.length+15 := by
  have hh := ha.half
  rw [List.toFinset_card_of_nodup g.nodup] at hh
  exact (demand_time r).trans (by omega)

theorem effort_le (x : Area) (j : ℕ) : x.2.1.length+j+1 ≤ effort x j := by
  have ht : x.2.1.length+1 ≤ (x.1.1+1)*(x.1.2.2+1)*(x.2.1.length+x.2.2.length+1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
  apply le_trans _ (Nat.mul_le_mul_right (j+1) ht)
  rw [Nat.add_mul,one_mul,Nat.mul_add,Nat.mul_one]; omega

theorem decide_time (g : Ground x D k) (ha : Admissible x.2.1.toFinset r)
    (h : Valid x r u) (z i : ℕ) :
    decideNext.time (((x,z),i),u) ≤ 3800*effort x r.length := by
  have := check_time g h z i (Greedy.demand (Greedy.remaining u.2)) (Greedy.remaining u.2)
  have hm := size_cost g (admissible h.advance ha)
  have hn := remaining_time u.2
  rw [Greedy.remaining,List.length_map,← h.advance.length_eq] at hm
  rw [← h.advance.length_eq] at hn
  unfold decideNext; scalar_time
  unfold Greedy.remaining at *
  have := effort_le x r.length
  omega

theorem runBatch_time (g : Ground x D k) (ha : Admissible x.2.1.toFinset r) (z : ℕ) :
    runBatch.time ((x,z),r) ≤ 135000*effort x r.length := by
  have := stage_time x
  have := batch_time g.graph ha (List.toFinset_card_le x.2.1) (x.1.2.2+x.1.2.2)
  unfold runBatch effort; scalar_time; unfold Greedy.stage; ring_nf at *; omega

theorem turn_time (g : Ground x D k) (ha : Admissible x.2.1.toFinset r) (z : ℕ) :
    turn.time ((x,z),r) ≤ 139000*effort x r.length := by
  have hh : Valid x r (Greedy.batch (Greedy.stage x) r) :=
    passed g.graph ha.legal (List.toFinset_card_le _) _
  have := size_cost g ha
  have := runBatch_time g ha z
  have := decide_time g ha hh z (Greedy.demand r)
  unfold turn; scalar_time
  have := effort_le x r.length
  split <;> omega

theorem tick_time (g : Ground x D k) (h : Safe x l z c o) :
    tick.time ((x,z),o) ≤ 140000*effort x l.length := by
  unfold tick; scalar_time
  cases o with
  | inl r =>
    change Served _ _ _ c l r at h
    have := turn_time g h.1 z
    rw [h.2.1.length_eq]
    simp only [Sum.elim]
    have := effort_le x r.length; omega
  | inr a =>
    simp only [Sum.elim]
    have := effort_le x l.length; omega

end
end P
end WM.Route.Greedy
