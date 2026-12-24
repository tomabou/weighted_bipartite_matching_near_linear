import WeightedMatching.Robust.Select

namespace WM.Robust
open Scale Lift
noncomputable section

def trial (M θ : ℝ) (i : ℕ) := θ / M^7 * 2^i
def loss (A L : ℕ) := 3*(1+2*(8*L))*A
def maxSize (A L k : ℕ) := (2*A + loss A L)*k

variable {T M θ D : ℝ} {i j k L A : ℕ}

theorem cover_two (hn : 0 ≤ T) (h₀ : T ≤ D) (h₁ : D ≤ T*2^j) :
    ∃ i ≤ j, D ≤ T*2^i ∧ T*2^i ≤ 2*D := by
  induction j with
  | zero =>
    rw [pow_zero,mul_one] at h₁
    refine ⟨0,le_rfl,by simpa,?_⟩
    rw [pow_zero,mul_one]
    linarith
  | succ j ih =>
    by_cases h : D ≤ T*2^j
    · obtain ⟨i,hi,ha,hb⟩ := ih h
      exact ⟨i,by omega,ha,hb⟩
    · refine ⟨j+1,le_rfl,h₁,?_⟩
      rw [pow_succ,← mul_assoc]
      linarith

theorem trial_end (hm : M = 2^L) (θ : ℝ) : trial M θ (12*L) = M^5*θ := by
  have h : 0 < M := hm.symm ▸ (by positivity : (0:ℝ) < 2^L)
  rw [trial,mul_comm 12,pow_mul,← hm,show M^12 = M^5*M^7 by ring]
  field_simp

theorem bracket (hm : M = 2^L) (hk : (k:ℝ) ≤ M^2) (hp : 0 < k)
    (ht : 0 < θ) (hd : θ ≤ M^5*D) (hu : D ≤ M^5*θ) :
    ∃ i ≤ 12*L, D ≤ k*trial M θ i ∧ k*trial M θ i ≤ 2*D := by
  have h : 0 < M := by rw [hm]; positivity
  have h₀ : (k:ℝ)*(θ/M^7) ≤ D := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hk ht.le).trans
      ((mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ M^2)).trans_eq (by ring))
  have h₁ : D ≤ (k:ℝ)*(θ/M^7)*2^(12*L) := by
    rw [mul_assoc,← trial,trial_end hm]
    exact hu.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hp))
  simpa only [trial,mul_assoc] using cover_two (by positivity) h₀ h₁

variable {ι V : Type} [DecidableEq ι] {G : Net ι V} {p q x : Vec V} {F B : Finset ι}

def Trial (G : Net ι V) (k A L : ℕ) (M T : ℝ) (p : Vec V) :=
  Chain G (scaled G T) A k (8*L) (T/M^3) p

theorem Trial.estimate (b : Size G M k) (ht : 0 < T)
    (h : Trial (rest G F p) k A L M T q) (hb : B.card ≤ k) (hd : cost G B x ≤ k*T) :
    finishCost (rest G F p) (scaled G T) q ≤ (loss A L:ℝ)*k := by
  have hm : 0 < M := by linarith [b.one]
  have he : ∀ e ∈ (rest G F p).E, scaled (rest G F p) T e ≤ 1/(T/M^3) := by
    intro e he
    rw [one_div,inv_div]
    exact div_le_div_of_nonneg_right (b.upper _ (Finset.mem_sdiff.mp he).1) ht.le
  apply (Chain.finish h he (x-p)).trans
  have hx := trial_upper b.pos ht hb hd F p
  apply (mul_le_mul_of_nonneg_left (add_le_add hx le_rfl)
    (by positivity : 0 ≤ (1+2*((8*L:ℕ):ℝ)) * A)).trans_eq
  unfold loss
  push_cast
  ring

theorem Trial.accepted (b : Size G M k) (ht : 0 < T)
    (h : Trial (rest G F p) k A L M T q) (hb : B.card ≤ k) (hd : cost G B x ≤ k*T)
    (hd' : k*T ≤ 2*cost G B x) (hf : F.card ≤ A*(k+1)) :
    (F ∪ saturated (rest G F p) T q).card ≤ maxSize A L k ∧
    cost G (F ∪ saturated (rest G F p) T q) (p+q) ≤ 2*loss A L*cost G B x := by
  have hh := h.estimate b ht hb hd
  constructor
  · have hg : (rest G F p).pos := fun _ he => b.pos _ (Finset.mem_sdiff.mp he).1
    have hc : (saturated (rest G F p) T q).card ≤ loss A L*k := by
      exact_mod_cast (sat_card hg ht q).trans hh
    apply (Finset.card_union_le _ _).trans
    rw [maxSize,add_mul,mul_assoc,mul_left_comm 2]
    exact Nat.add_le_add (hf.trans (Nat.mul_le_mul_left _ (by have := b.budget; omega))) hc
  · apply (sat_rest b.pos ht p q F).trans
    apply (mul_le_mul_of_nonneg_left hh ht.le).trans
    convert mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α := ℝ) (loss A L)) using 1 <;> ring

end
end WM.Robust
