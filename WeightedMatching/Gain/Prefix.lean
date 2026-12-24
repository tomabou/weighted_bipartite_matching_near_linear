import WeightedMatching.Panel.Programs

/-! Store the first digit of a fixed width index at the root of the gain trie.
A child with a wider address space may share the entire ancestor trie. -/
namespace WM.Gain
open Machine Machine.Code
noncomputable section

abbrev T := Trie.T ℝ

def step (p : ℕ × ℕ) : ℕ × ℕ := (p.1/2,2*p.2+(p.1-2*(p.1/2)))
def rev (n i : ℕ) := (step^[n] (i,0)).2

theorem quotient (n i : ℕ) : (step^[n] (i,0)).1=i/2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',step]; simp only [ih,Nat.div_div_eq_div_mul,pow_succ]
theorem succ (n i : ℕ) : rev (n+1) i=2*rev n i+i/2^n%2 := by
  unfold rev; rw [Function.iterate_succ_apply',step]; simp only [quotient,Nat.mod_eq_sub_mul_div]
theorem lt (n i : ℕ) : rev n i<2^n := by
  induction n with
  | zero => simp [rev]
  | succ n ih => rw [succ,pow_succ]; omega
theorem inj {n i j : ℕ} (h : rev n i=rev n j) (hq : i/2^n=j/2^n) : i=j := by
  induction n with
  | zero => simpa using hq
  | succ n ih =>
    rw [succ,succ] at h
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at hq
    apply ih <;> omega

def price (n : ℕ) (t : T) (i : ℕ) := Trie.price n t (rev n i)
def put (n : ℕ) (t : T) (i : ℕ) (a : ℝ) := Trie.put n t (rev n i,a)
def widen (t : T) : T := .node none t .empty
def pad (k : ℕ) (t : T) := widen^[k] t

theorem price_put {n i j : ℕ} (hi : i<2^n) (hj : j<2^n) (t : T) (a : ℝ) :
    price n (put n t i a) j=if j=i then a else price n t j := by
  have he : rev n j=rev n i ↔ j=i := ⟨fun e => inj e (by rw [Nat.div_eq_of_lt hj,Nat.div_eq_of_lt hi]),
    fun e => by rw [e]⟩
  simp only [price,put,Trie.price,Route.Panel.lookup_put _ _ _ (lt n i) (lt n j),he]

theorem price_widen {n i : ℕ} (hi : i<2^(n+1)) (t : T) :
    price (n+1) (widen t) i=if i<2^n then price n t i else 0 := by
  have hh : i/2^n<2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
    rw [mul_comm]; rwa [pow_succ] at hi)
  simp only [price,Trie.price,Trie.lookup,succ,Trie.get,Trie.even,decide_eq_true_eq]
  split_ifs with he hi' hi'
  · rw [Nat.div_eq_of_lt hi']; simp; rfl
  · have hd := Nat.le_div_iff_mul_le (show 0<2^n by positivity) |>.mpr
      (show 1*2^n≤i by omega)
    omega
  · rw [Nat.div_eq_of_lt hi'] at he; simp at he; omega
  · change (Trie.get n .empty _).getD (0:ℝ)=0
    rw [Trie.get_empty]; rfl

theorem price_pad {n k i : ℕ} (hi : i<2^(n+k)) (t : T) :
    price (n+k) (pad k t) i=if i<2^n then price n t i else 0 := by
  induction k with
  | zero => rw [Nat.add_zero] at hi; rw [if_pos hi]; rfl
  | succ k ih =>
    rw [← Nat.add_assoc] at hi ⊢; rw [pad,Function.iterate_succ_apply',price_widen hi]
    split
    · next ha => exact ih ha
    · next ha =>
      have : 2^n ≤ (2:ℕ)^(n+k) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [if_neg (by omega)]

end
end WM.Gain
