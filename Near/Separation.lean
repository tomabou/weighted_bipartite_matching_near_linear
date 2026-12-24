import Near.Primes
import Mathlib.Tactic.FieldSimp

namespace WM.Near.Primes
noncomputable section

def price (p : ℕ) : ℝ := 1/(p:ℝ)
def sum (l : List ℕ) := (l.map price).sum

variable {p : ℕ} {l r : List ℕ}

theorem clear_except (hp : p.Prime) (hl : ∀ q ∈ l, Nat.Prime q) (hn : p ∉ l) :
    ∃ a b : ℕ, ¬ p ∣ b ∧ (b:ℝ) * sum l = a := by
  induction l with
  | nil => exact ⟨0,1,fun h => hp.ne_one (Nat.eq_one_of_dvd_one h),by simp [sum]⟩
  | cons q l ih =>
    rw [List.mem_cons] at hn
    obtain ⟨hne,hn⟩ := not_or.mp hn
    have hq := hl _ List.mem_cons_self
    obtain ⟨a,b,hu,he⟩ := ih (fun _ hx => hl _ (List.mem_cons_of_mem _ hx)) hn
    refine ⟨b+q*a,b*q,?_,?_⟩
    · rw [hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp hq]
      exact not_or.mpr ⟨hu,hne⟩
    · have hq' : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      change ((b*q:ℕ):ℝ) * (1/(q:ℝ) + sum l) = _
      push_cast
      rw [mul_add,mul_assoc,show (q:ℝ)*(1/(q:ℝ)) = 1 by field_simp, mul_one,
        mul_comm (b:ℝ) (q:ℝ),mul_assoc,he]

/-- An equality of costs cannot omit a prime occurring exactly once. -/
theorem subset_of_sum (hl : ∀ q ∈ l, Nat.Prime q) (hr : ∀ q ∈ r, Nat.Prime q)
    (hd : l.Nodup) (he : sum l = sum r) : l ⊆ r := by
  intro p hp
  have h := hl p hp
  by_contra hn
  obtain ⟨a,b,hb,ha⟩ := clear_except h
    (l:=l.erase p) (fun _ hx => hl _ (List.erase_subset hx)) hd.not_mem_erase
  obtain ⟨c,d,hd',hc⟩ := clear_except h hr hn
  have hv : 1/(p:ℝ) + sum (l.erase p) = sum r :=
    ((List.perm_cons_erase hp).map price).sum_eq.symm.trans he
  have hz : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne_zero
  have eq : b*d + p*(d*a) = p*(b*c) := by
    apply Nat.cast_injective (R:=ℝ)
    push_cast
    calc
      _ = (p:ℝ)*b*d*(1/(p:ℝ) + sum (l.erase p)) := by rw [← ha]; field_simp
      _ = (p:ℝ)*(b*c) := by rw [hv,← hc]; ring
  apply (not_or.mpr ⟨hb,hd'⟩)
  exact h.dvd_mul.mp ((Nat.dvd_add_left (dvd_mul_right p (d*a))).mp
    (eq.symm ▸ dvd_mul_right p (b*c)))

end
end WM.Near.Primes
