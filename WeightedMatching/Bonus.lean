import WeightedMatching.Correct

/-! The cardinality bonus of §1.3, applied to negated costs. -/
namespace WM
namespace Algo

variable {W : Type} [AddCommGroup W] [LinearOrder W] [One W]

def magnitude (x : W) : W := if decide (0 ≤ x) then x else 0 - x

def mass (E : Edges W) : W := E.foldl (fun t e => t + magnitude (wt e)) 0

def bonus (E : Edges W) : W := 1 + (mass E + mass E)

def adjusted (b : W) (e : Edge W) : W := b - wt e

variable [IsOrderedAddMonoid W] {G : Instance W} {P M : Edges W}

omit [One W] in
theorem mass_eq (E : Edges W) : mass E = total (fun e => |wt e|) E := by
  have mag : ∀ x : W, magnitude x = |x| := by
    intro x
    by_cases h : 0 ≤ x
    · simp [magnitude,h,abs_of_nonneg h]
    · simp [magnitude,h,abs_of_neg (lt_of_not_ge h)]
  unfold mass total
  simp only [mag, List.sum_eq_foldl, List.foldl_map]

omit [One W] in
theorem mass_nonneg (E : Edges W) : 0 ≤ mass E := by
  rw [mass_eq]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  exact abs_nonneg _

omit [One W] in
theorem total_bound (h : Matching G.edges M) : |total wt M| ≤ mass G.edges := by
  rw [mass_eq, total, total, ← List.sum_toFinset _ h.nodup, ← List.sum_toFinset _ G.nodup]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hmem => List.mem_toFinset.mpr (h.sub (List.mem_toFinset.mp hmem)))
    (fun _ _ _ => abs_nonneg _)

omit [One W] [LinearOrder W] [IsOrderedAddMonoid W] in
theorem adjusted_sum (M : Edges W) (b : W) :
    total (adjusted b) M = M.length • b - total wt M := by
  unfold total
  induction M with
  | nil => simp
  | cons e M ih =>
    rw [List.length_cons, succ_nsmul, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      ih, adjusted]
    abel

theorem bonus_strict (hone : 0 < (1 : W)) (hM : Matching G.edges M)
    (hP : Matching G.edges P) (hlen : M.length < P.length) :
    total (adjusted (bonus G.edges)) M < total (adjusted (bonus G.edges)) P := by
  have hp := (abs_le.mp (total_bound hP)).2
  have hm := (abs_le.mp (total_bound hM)).1
  have hbn : 0 ≤ bonus G.edges :=
    add_nonneg hone.le (add_nonneg (mass_nonneg _) (mass_nonneg _))
  have hstep : total wt P - total wt M < bonus G.edges := by
    calc
      _ ≤ mass G.edges - -mass G.edges := sub_le_sub hp hm
      _ = mass G.edges + mass G.edges := sub_neg_eq_add _ _
      _ < _ := lt_add_of_pos_left _ hone
  rw [adjusted_sum, adjusted_sum, sub_lt_sub_iff]
  apply lt_of_lt_of_le _ (add_le_add
    (nsmul_le_nsmul_left hbn (Nat.succ_le_of_lt hlen)) le_rfl)
  rw [succ_nsmul, add_assoc]
  exact add_lt_add_left (sub_lt_iff_lt_add.mp hstep) _

theorem bonus_perfect (hone : 0 < (1 : W))
    (h : Best G.edges (adjusted (bonus G.edges)) M) (hp : Perfect G P) :
    Perfect G M := by
  obtain ⟨hl,hr⟩ := hp.toMatching.perfect_iff.mp hp
  have hle := h.1.length_le_cap
  have hge : P.length ≤ M.length := le_of_not_gt (fun hn =>
    (bonus_strict hone h.1 hp.toMatching hn).not_ge (h.2 P hp.toMatching))
  apply h.1.perfect_iff.mpr
  unfold Instance.cap at hle
  omega

theorem bonus_cheapest (h : Best G.edges (adjusted (bonus G.edges)) M)
    (hp : Perfect G M) : Cheapest G M := by
  refine ⟨hp,fun P hP => ?_⟩
  have hl : P.length = M.length :=
    (hP.toMatching.perfect_iff.mp hP).1.trans (hp.toMatching.perfect_iff.mp hp).1.symm
  have hs := h.2 P hP.toMatching
  rwa [adjusted_sum, adjusted_sum, hl, sub_le_sub_iff_left] at hs

end Algo
end WM
