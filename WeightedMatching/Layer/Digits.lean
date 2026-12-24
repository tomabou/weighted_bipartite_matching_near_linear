import WeightedMatching.Patch.Single
import WeightedMatching.Pricing.Partition

/-! Computing the natural part of a bounded ratio. Both the
integer and the residual are accumulated one binary digit at a time. -/
namespace WM.Layer
open Machine Machine.Code
noncomputable section

def digit (s : ℕ × ℝ) : ℕ × ℝ :=
  if decide (1 ≤ s.2+s.2) then (s.1+s.1+1,s.2+s.2-1) else (s.1+s.1,s.2+s.2)
def parts (k : ℕ) (x : ℝ) := (digit^[k]) (0,x)
def floor (k : ℕ) (x : ℝ) := (parts k (x/2^k)).1
namespace P
def digit : Code ℝ Layer.digit :=
  let a := arg.snd.binary arg.snd .plus
  let b := arg.fst.binary arg.fst .plusI
  branch ((atom .one).binary a .le) ((b.binary (atom .oneI) .plusI).pair
    (a.binary (atom .one) .minus)) (b.pair a)
def init : Code ℝ (fun t : ℕ × ℝ => ((0:ℕ),t.2/2^t.1)) :=
  (atom .zeroI).pair (arg.snd.binary (arg.fst.seq powTwo) (.quotient (div_zero (G₀ := ℝ))))
def floor : Code ℝ (fun a : ℕ × ℝ => Layer.floor a.1 a.2) :=
  (times arg.fst init (arg.snd.seq digit)).fst
theorem floor_time (k : ℕ) (x : ℝ) : floor.time (k,x) ≤ 110*(k+1) := by
  rw [floor,fst,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (times_le _ _ _ _ 84 ?_) _) _)
  · have := powTwo_time (W := ℝ) k
    unfold init; scalar_time; omega
  · intro s; unfold digit; scalar_time; split <;> omega
end P

theorem reach (k : ℕ) (x : ℝ) :
    let s := parts k x
    s.1 < 2^k ∧ s.1+s.2 = (2:ℝ)^k*x ∧
    (0 ≤ x → 0 ≤ s.2) ∧ (x < 1 → s.2 < 1) := by
  induction k with
  | zero => simp [parts]
  | succ k ih =>
    dsimp only [parts] at *
    rw [Function.iterate_succ_apply',pow_succ,pow_succ]
    generalize digit^[k] (0,x) = s at *
    obtain ⟨hk,he,hp,hl⟩ := ih
    unfold digit; simp only [decide_eq_true_eq]; split <;> dsimp only <;> push_cast
    all_goals refine ⟨by omega,by linarith,fun h => by linarith [hp h],fun h => by linarith [hl h]⟩

variable {k : ℕ} {x : ℝ}
theorem floor_lt (k : ℕ) (x : ℝ) : floor k x < 2^k := (reach k _).1
theorem floor_le (k : ℕ) (h : 0 ≤ x) : (floor k x:ℝ) ≤ x := by
  obtain ⟨_,he,hp,_⟩ := reach k (x/2^k)
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)] at he
  exact (le_add_of_nonneg_right (hp (by positivity))).trans_eq he
theorem le_floor (h : x < 2^k) : x < (floor k x:ℝ)+1 := by
  obtain ⟨_,he,_,hl⟩ := reach k (x/2^k)
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)] at he
  exact he.symm.trans_lt (add_lt_add_left (hl ((div_lt_one (by positivity)).mpr h)) _)

end
end WM.Layer
