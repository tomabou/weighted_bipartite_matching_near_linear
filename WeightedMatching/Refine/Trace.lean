import WeightedMatching.Refine.Change

namespace WM.Route.Refine
open Cut Finset

def depth (X : Verts) (r : Owners) (v : ℕ) := Nat.log 2 (count X r (r v))
def reserve (X : Verts) (r : Owners) (m : Mass) := ∑ v ∈ X, m v * depth X r v

variable {X S : Verts} {n v u i j : ℕ} {r s q : Owners} {e : Notice} {l k : List Notice}
  {m : Mass}

theorem depth_le (h : X.card ≤ 2^n) (r : Owners) (v : ℕ) : depth X r v ≤ n := by
  have he := (card_le_card (fiber_sub X r (r v))).trans h
  exact (Nat.log_mono_right (b := 2) he).trans (by rw [Nat.log_pow (by decide)])

theorem reserve_bound (h : X.card ≤ 2^n) (r : Owners) (m : Mass) :
    reserve X r m ≤ n*volume m X := by
  rw [mul_comm,volume,sum_mul]
  exact sum_le_sum fun v _ => Nat.mul_le_mul_left _ (depth_le h _ v)

theorem refines.depth (h : refines X r q) (hv : v ∈ X) :
    Refine.depth X q v ≤ Refine.depth X r v :=
  Nat.log_mono_right (card_le_card (h.subset hv))

theorem Change.half (h : Change X n r e q) (hv : v ∈ moved e) :
    depth X q v+1 ≤ depth X r v := by
  have he : count X q (q v)*2 ≤ count X r (r v) := by
    rw [h.target hv,h.source hv,mul_comm,count,h.fresh]
    exact h.light
  have ht := Nat.log_mono_right (b := 2) he
  rwa [Nat.log_mul_base (by decide) (count_pos (name _ (h.subX hv))).ne'] at ht

theorem Change.spend (h : Change X n r e q) (m : Mass) :
    reserve X q m+volume m (moved e) ≤ reserve X r m := by
  rw [reserve,← inter_eq_right.mpr h.subX,volume,← filter_mem_eq_inter, sum_filter,← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  by_cases hs : v ∈ moved e
  · rw [if_pos hs,← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (h.half hs)
  · rw [if_neg hs,add_zero]; exact Nat.mul_le_mul_left _ (h.finer.depth hv)

theorem Change.replace (h : Change X n r e q) (he : ∀ v ∈ X, r v = s v) : Change X n s e q :=
  ⟨h.fit,by rw [← same_names he]; exact h.new,h.distinct,h.nonempty,
    by rw [← same_fiber he]; exact h.sub,by rw [count,← same_fiber he]; exact h.light,
    fun v hv => (h.eq v hv).trans (by simp [redirect,he v hv])⟩

namespace Trace
theorem refl (X : Verts) (n : ℕ) (r : Owners) : Trace X n r [] r := .nil (fun _ _ => rfl)

theorem replace (h : Trace X n r l q) (he : ∀ v ∈ X, r v = s v) : Trace X n s l q := by
  cases h with
  | nil hh => exact .nil (fun v hv => (hh v hv).trans (he v hv))
  | cons hh ht => exact .cons (hh.replace he) ht

theorem append (h : Trace X n r l s) (h' : Trace X n s k q) : Trace X n r (l++k) q := by
  induction h with
  | nil he => exact h'.replace he
  | cons he _ ih => exact .cons he (ih h')

variable (h : Trace X n r l q)
include h
theorem finer : refines X r q := by
  induction h with
  | nil he => exact fun u hu v hv e => by rwa [he _ hu,he _ hv] at e
  | cons he _ ih => exact he.finer.trans ih
theorem size : (names X r).card+l.length = (names X q).card := by
  induction h with
  | nil he => rw [same_names he,List.length_nil,add_zero]
  | cons he _ ih =>
    rw [he.growing,card_insert_of_notMem he.new] at ih
    rw [List.length_cons]; omega
end Trace
end WM.Route.Refine
