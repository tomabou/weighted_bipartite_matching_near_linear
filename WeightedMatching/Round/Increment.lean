import WeightedMatching.Round.Coefficient

/-! Resetting reported coordinates after one update (§5.4). -/
namespace WM.Round
open Scale

noncomputable section
variable {ι P : Type} {G : System ι P} {L M K : ℕ} {S : State ι} {q : Query P} {e : ι}

variable [DecidableEq ι]

/-- Mathematical coordinates outside the live set will never be read. -/
def refresh (S : State ι) (L : ℕ) (M : ℝ) (H : Finset ι) (t : Vec ι) : State ι where
  live := S.live.filter (fun e => e ∉ H ∨ t e ≤ M^4)
  s := t
  w := fun e => if e ∈ H then coefficient L (t e) else S.w e

theorem refresh_valid (b : Setup G L M K) (v : Valid G M K S) {H : Finset ι} {t : Vec ι}
    (h : ∀ e ∈ S.live, e ∉ H → |slope (t e) - S.w e| ≤ eps K * S.w e) :
    Valid G M K (refresh S L M H t) := by
  have hr (e : ι) (he : e ∈ (refresh S L M H t).live) (hH : e ∈ H) :
      Reset M K (t e) (coefficient L (t e)) :=
    coefficient_reset b ((Finset.mem_filter.mp he).2.resolve_left (not_not.mpr hH))
  refine ⟨fun _ he => v.sub (Finset.mem_filter.mp he).1,?_,?_,?_⟩
  · intro e he
    simp only [State.u,refresh]
    split
    · rename_i hH
      exact (hr e he hH).rel b.pos b.oneR (by simp only [sub_self,abs_zero,mul_zero]; exact (eta_pos b.oneR).le)
    · exact h e (Finset.mem_filter.mp he).1 (by assumption)
  · intro e he
    simp only [refresh]
    split
    · exact (hr e he (by assumption)).lower
    · exact v.lower _ (Finset.mem_filter.mp he).1
  · intro e he
    simp only [refresh]
    split
    · exact (hr e he (by assumption)).upper
    · exact v.upper _ (Finset.mem_filter.mp he).1

end
end WM.Round
