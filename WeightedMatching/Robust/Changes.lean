import WeightedMatching.Robust.SweepCode

/-! Each edge contributes two events. The two increments cancel at
coincident times. An event on the excluded right boundary is inert. -/
namespace WM.Robust.Events
open Machine Machine.Code Scale Expansion Lift
noncomputable section

abbrev Row := ℝ × ℝ × ℝ × ℝ

def delta (L : ℝ) (x : Row) :=
  let a := clipped x.1 x.2.1
  if x.2.2.1 ≤ x.2.2.2 then clipped x.1 (x.2.1-L) - a
  else a - clipped x.1 (x.2.1+L)

def point (L i d : ℝ) : Event ℝ := if L ≤ i then (0,0) else (i,d)

def points (L : ℝ) (x : Row) : List (Event ℝ) :=
  [point L x.2.2.1 (delta L x),point L x.2.2.2 (0-delta L x)]

def total (L : ℝ) (xs : List Row) := xs.flatMap (points L)
def choose (n : ℕ) (L : ℝ) (xs : List Row) := best n L (total L xs)

def changed (L : ℝ) (x : Row) (z : ℝ) :=
  x.2.1 - (if z < x.2.2.1 then 0 else L) + (if z < x.2.2.2 then 0 else L)

variable {L i j d z : ℝ} {n : ℕ} {xs : List Row}

theorem valid_point (hp : 0 < L) (hi : 0 ≤ i) (d : ℝ) :
    0 ≤ (point L i d).1 ∧ (point L i d).1 < L := by
  unfold point; split
  · exact ⟨le_rfl,hp⟩
  · exact ⟨hi,lt_of_not_ge (by assumption)⟩

theorem point_term (hz : z < L) (i d : ℝ) :
    (if (point L i d).1 ≤ z then (point L i d).2 else 0) = if z < i then 0 else d := by
  unfold point
  split
  · next h => rw [if_pos (hz.trans_le h),ite_self]
  · simp [← not_le]

theorem changes_amount (hz : z < L) (x : Row) :
    amount (points L x) z = clipped x.1 (changed L x z) - clipped x.1 x.2.1 := by
  rw [points,amount_cons,amount_cons,point_term hz,point_term hz,show amount [] z = 0 from rfl]
  unfold changed
  split
  · next hi =>
    split
    · simp
    · next hj =>
      rw [delta,if_neg (by linarith),sub_zero]
      ring
  · next hi =>
    split
    · next hj =>
      rw [delta,if_pos (by linarith),add_zero]
      ring_nf
    · rw [sub_add_cancel]
      ring

theorem total_amount (hz : z < L) (xs : List Row) :
    amount (total L xs) z =
    (xs.map (fun x => clipped x.1 (changed L x z) - clipped x.1 x.2.1)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,← ih,← changes_amount hz x]
    simp [amount,total]

theorem total_length (L : ℝ) (xs : List Row) : (total L xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show total L (x::xs) = points L x ++ total L xs from rfl,List.length_append,ih]
    simp [points]; omega

theorem choose_le (hn : 2*xs.length ≤ 2^n) (hp : 0 < L)
    (he : ∀ u ∈ xs, 0 ≤ u.2.2.1 ∧ 0 ≤ u.2.2.2) :
    0 ≤ choose n L xs ∧ choose n L xs < L ∧
    ∀ ξ, 0 ≤ ξ → amount (total L xs) (choose n L xs) ≤ amount (total L xs) ξ := by
  apply best_spec ((total_length L xs).trans_le hn) hp
  intro a ha
  obtain ⟨x,hx,hh⟩ := List.mem_flatMap.mp ha
  simp only [points,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl
  · exact valid_point hp (he x hx).1 _
  · exact valid_point hp (he x hx).2 _

end
end WM.Robust.Events
