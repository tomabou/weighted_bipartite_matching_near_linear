import WeightedMatching.Greedy.Tick

namespace WM.Route.Greedy
open Machine Machine.Code
noncomputable section
variable {x : Area} {D k : ℕ} {l : List Pair}

def bound (x : Area) (k m : ℕ) := 141000*effort x m*(factor x*k+1)

theorem P.solve_time (g : Ground x D k) (h : Good x.2.1.toFinset l) (z : ℕ) :
    P.solve.time (x,k,z,l) ≤ bound x k l.length := by
  have hc := loopCount_time (x,k,z,l)
  have hs := start_time (x,k,z,l)
  have he := effort_le x l.length
  apply le_trans (times_inv loopCount start _ (x,k,z,l) (fun o => ∃ c, Safe x l z c o)
    (140000*effort x l.length+25) ?_ ?_)
  · dsimp only at hc hs ⊢
    have := Nat.le_mul_of_pos_left (Greedy.factor x*k) (show 0 < effort x l.length by omega)
    unfold bound
    ring_nf at *
    omega
  · exact ⟨0,init_safe h z⟩
  · rintro o ⟨c,hc⟩
    have := tick_time g hc
    refine ⟨?_,c+1,safe_tick g hc⟩
    scalar_time; omega

def Answer (x : Area) (k z : ℕ) (pairs : List Pair) (o : Outcome) :=
  o.elim (fun r => Served x.2.1.toFinset x.2.2.toFinset (x.1.2.2+x.1.2.2)
    (factor x*k) pairs r ∧ demand r ≤ z)
    (Large x.2.1.toFinset x.2.2.toFinset x.1.2.1 z)

theorem route_or_cut (g : Ground x D k) (h : Good x.2.1.toFinset l) (z : ℕ) :
    let r := P.solve.run (x,k,z,l)
    Answer x k z l r.val ∧ r.time ≤ bound x k l.length := by
  dsimp only; rw [Code.value]
  refine ⟨?_,P.solve_time g h z⟩
  have hh := correct g h z
  dsimp only at hh
  cases he : solve (x,k,z,l) <;> rw [he] at hh
  · exact hh
  · exact hh.1

end
end WM.Route.Greedy
