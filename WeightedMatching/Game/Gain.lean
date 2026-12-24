import WeightedMatching.Game.Average

namespace WM.Route.Game
open Finset
noncomputable section

variable {V A : Verts} {p q : Dist} {z : Rows} {m : Links} {a : Link} {v i k : ℕ}

theorem avg_pos (V : Verts) (k : ℕ) (p q : Dist) :
    value V k p + value V k q ≤ 2*value V k (avg p q) := by
  rw [value,value,value,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  unfold avg
  have := concave (2*k) (p i) (q i)
  unfold gain at this
  linarith

theorem coord (hp : Law V p) (hq : Law V q) (ha : cross A a)
    (hi : i ∈ V) (j : ℕ) :
    score j (p i)+score j (q i)+(1/3)*(p i+q i) ≤
      2*score j (avg p q i)+(4/3)*(mismatch A a.1 i*p i + mismatch A a.2 i*q i) + dust j := by
  have hx := gain_lower j (x := p i) (y := q i) (by linarith [hp.le_one hi]) (hq.nonneg i hi)
  have hy := gain_lower j (x := q i) (y := p i) (by linarith [hq.le_one hi]) (hp.nonneg i hi)
  unfold gain at hx hy
  rw [add_comm (q i)] at hy
  unfold avg
  by_cases hv : a.1 ∈ A <;> by_cases hw : a.2 ∈ A <;> by_cases h : i ∈ A <;>
    simp [mismatch,cross,hv,hw,h] at ha ⊢ <;> linarith only [hx,hy]

theorem pair (hp : Law V p) (hq : Law V q) (hs : V.card < 2^k) (hk : 2 ≤ k)
    (A : Verts) (a : Link) :
    value V k p + value V k q + (1/2)*(if cross A a then (1:ℝ) else 0) ≤
      2*value V k (avg p q)+(4/3)*(loss V A a.1 p+loss V A a.2 q) := by
  split
  · next ha =>
    have he := sum_le_sum (s := V) fun i hi => coord hp hq ha hi (2*k)
    simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hp.sum,hq.sum] at he
    unfold value loss
    linarith only [he,dust_le hs hk]
  · linarith only [avg_pos V k p q,hp.loss_pos A a.1,hq.loss_pos A a.2]

theorem progress (h : System V z) (hc : Covers V m) (A : Verts)
    (hs : V.card < 2^k) (hk : 2 ≤ k) :
    potential V k z + (1/2)*cost m A ≤
      potential V k (mix z m)+(4/3)*error V A z := by
  rw [potential,potential,error,hc.sum,hc.sum,hc.sum,cost_cast,
    ← List.sum_map_mul_left,← List.sum_map_mul_left,
    ← List.sum_map_add,← List.sum_map_add]
  apply List.sum_le_sum
  intro e he
  rw [mix_eq hc.nodup he (.inl rfl),mix_eq hc.nodup he (.inr rfl),← two_mul]
  exact pair (h _ (hc.inside _ he).1) (h _ (hc.inside _ he).2) hs hk A e

theorem potential_pos (h : System V z) (k : ℕ) : 0 ≤ potential V k z :=
  sum_nonneg fun _ hv => sum_nonneg fun _ hi => score_pos _ ((h _ hv).nonneg _ hi)

theorem potential_limit (h : System V z) (k : ℕ) :
    potential V k z ≤ (2:ℝ)*k*V.card := by
  have hh : ∀ v ∈ V, value V k (z v) ≤ 2*(k:ℝ) := by
    intro v hv
    apply le_trans (sum_le_sum (s := V) fun i _ => score_le (2*k) (z v i))
    rw [← mul_sum,(h v hv).sum]; push_cast; linarith
  exact le_trans (sum_le_sum hh) (by rw [sum_const,nsmul_eq_mul,mul_comm])

/-- State invariant after r ordinary responses, with a strict
potential increment for every ordinary round. -/
structure Account (V : Verts) (k r : ℕ) (l : Links) : Prop where
  feasible : ∃ z : Rows, System V z ∧
    (∀ A, error V A z ≤ cost l A) ∧
    ((r:ℝ)*V.card/10 ≤ potential V k z) ∧
    (0 < r → (r:ℝ)*V.card/10 < potential V k z)

variable {l : Links} {r : ℕ}

theorem zero_account (V : Verts) (k : ℕ) : Account V k 0 [] :=
  ⟨initial,initial_law V,by simp [initial_error],by simpa using potential_pos (initial_law V) k,
    by simp⟩

theorem Account.next (acc : Account V k r l) (hv : 0 < V.card) (hs : V.card < 2^k)
    (hk : 2 ≤ k) (hc : Covers V m) (ha : V.card ≤ 4*cost m A) (hb : 100*cost l A ≤ V.card) :
    Account V k (r+1) (m++l) := by
  obtain ⟨z,hz,he,hh,_⟩ := acc.feasible
  have h1 : (V.card:ℝ) ≤ 4*cost m A := by exact_mod_cast ha
  have h2 : (100:ℝ)*cost l A ≤ V.card := by exact_mod_cast hb
  have h3 : (0:ℝ) < V.card := by exact_mod_cast hv
  have ht : ((↑(r+1:ℕ)):ℝ)*V.card/10 < potential V k (mix z m) := by
    push_cast
    linarith only [progress hz hc A hs hk,hh,he A,h1,h2,h3]
  refine ⟨mix z m,hz.mix hc,fun S => ?_,ht.le,fun _ => ht⟩
  rw [cost_append,Nat.cast_add,add_comm]
  exact (error_change hz hc S).trans (add_le_add_right (he S) _)

theorem Account.rounds (acc : Account V k r l) (hk : 2 ≤ k) :
    r < 20*k := by
  by_cases hr : 0 < r
  · obtain ⟨z,hz,_,_,ht⟩ := acc.feasible
    have hq : (r:ℝ)*V.card < (20*(k:ℝ))*V.card := by
      linarith only [ht hr,potential_limit hz k]
    exact_mod_cast (lt_of_mul_lt_mul_right hq (Nat.cast_nonneg _))
  · omega

end
end WM.Route.Game
