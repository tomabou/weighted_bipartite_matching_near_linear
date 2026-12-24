import WeightedMatching.Fast.Growth

/-! Check the hypotheses of the fast routine on the actual size.
No unknown asymptotic threshold is built into the program. The tests use
only integer sizes and evaluate closed recurrences at fixed depth. -/
namespace WM.Gate
open Chain
noncomputable section

def protect (D : ℕ) (x : ℕ × ℕ) := 2*Robust.loss (Sizing.loss D x) x.2
def check (D J : ℕ) : ℕ → Request → ℕ × Bool
  | 0,a => (a.2.1,true)
  | r+1,a =>
    let y := check D J r (smaller D J r a)
    (combine (Ruler.loss D a.1) (protect D a.1) y.1,
      decide (capacity D J r a≤Ruler.size a.1.2^2) && y.2)
abbrev Values := (ℕ × ℕ × ℕ) × (ℕ × ℕ) × ℕ × Bool
def select (v : Values) :=
  decide (v.1.1≤v.2.1.1) && decide (v.1.2.1≤v.2.1.2) &&
    decide (v.1.2.2≤v.2.1.2) && decide (v.2.2.1≤v.1.2.2) && v.2.2.2
def assess (J L : ℕ) (u : ℕ × Bool) : Bool :=
  select ((5*depth J,5*ports J^levels,K J L),(L,2^L),u)

def test (J L : ℕ) := assess J L (check (depth J) J levels (req (top J L)))

variable {D J r L : ℕ} {p : ℕ → Stage.Limits}

theorem checked (D J r : ℕ) (x : Stage.Limits) :
    (check D J r (req x)).1=loss D J r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [check,smaller_eq,loss]; dsimp only; rw [ih]; rfl

theorem passes {x : Stage.Limits} (h : Ready D J r x) : (check D J r (req x)).2=true := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [Ready] at h
    simp only [check,smaller_eq,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨h.2.1.max,ih h.2.2⟩

def sizeAt (D k r : ℕ) (m : ℝ) :=
  (Cable.width (Canopy.height D):ℝ)^r*m ≤ (Ruler.size k:ℝ)^3
theorem sizeAt.up {m : ℝ} (h : sizeAt D L (r+1) m) : sizeAt D L r (Atlas.amplification D*m) := by
  have he : (Cable.width (Canopy.height D):ℝ)=Atlas.amplification D := by
    simp only [Cable.width,Atlas.amplification]; push_cast; rfl
  unfold sizeAt at *
  rw [pow_succ,mul_assoc,he] at h
  rw [he]; exact h
theorem sizeAt.le {m : ℝ} (h : sizeAt D L r m) : m ≤ (Ruler.size L:ℝ)^3 := by
  have ha : (1:ℝ)≤(Cable.width (Canopy.height D):ℝ) := by
    exact_mod_cast Nat.succ_pos (4*Canopy.height D)
  by_cases hm : 0≤m
  · exact (le_mul_of_one_le_left hm (one_le_pow₀ ha)).trans h
  · exact (lt_of_not_ge hm).le.trans (by positivity)
theorem sizeAt.top (h : 5*ports J^levels≤2^L) :
    sizeAt (depth J) L levels (5*(Ruler.size L:ℝ)) := by
  have ha : (5:ℝ)*(ports J:ℝ)^levels ≤ Ruler.size L := by
    change 5*ports J^levels ≤ Ruler.size L at h
    exact_mod_cast h
  have hb : (1:ℝ)≤Ruler.size L := by exact_mod_cast Ruler.size_pos L
  change (ports J:ℝ)^levels*(5*_) ≤ _
  rw [← mul_assoc,mul_comm _ (5:ℝ)]
  exact (mul_le_mul_of_nonneg_right ha (by positivity : 0≤(Ruler.size L:ℝ))).trans
    (by rw [← pow_two]; exact pow_le_pow_right₀ hb (by decide))

theorem verified (a : Geometry D J r p) (hd : 1≤D) (hL : 16≤L) (hx : 5*D≤L)
    (hm : sizeAt D L r (p L).mass) (ht : (check D J r (req (p L))).2=true) :
    Ready D J r (p L) := by
  induction r generalizing p with
  | zero => exact ⟨a.room L,a.depth L⟩
  | succ r ih =>
    simp only [check,smaller_eq,Bool.and_eq_true,decide_eq_true_eq] at ht
    refine ⟨a.ports L,?_,ih a.child hm.up ht.2⟩
    refine ⟨?_,a.room L,?_,?_,ht.1,?_,?_,?_⟩
    · change (p L).d<(p L).last; have := a.depth L; omega
    · change Ruler.Wide D (p L).n (p L).k
      rw [a.exact]; exact ⟨hd,hx,hL,a.width L⟩
    · change 3*(p L).m+1≤3*(p L).m+length D J r (req (p L))+1; omega
    · exact pow_pos (Sizing.root_pos ..) _
    · change length D J r (req (p L))≤3*(p L).m+length D J r (req (p L))+1; omega
    · change (p L).mass≤(Ruler.size (p L).k:ℝ)^3
      rw [a.exact]; exact hm.le

theorem safe (hj : 3≤J) (ht : test J L=true) : Good J L := by
  simp only [test,assess,select,Bool.and_eq_true,decide_eq_true_eq,checked] at ht
  obtain ⟨⟨⟨⟨hd,hm⟩,hc⟩,ha⟩,hv⟩ := ht
  have h₁ : 1≤J := by omega
  have h₂ : 16≤depth J := by unfold depth levels; omega
  have hL : 16≤L := by omega
  exact ⟨hL,verified (geometry h₁) (by omega) hL hd (sizeAt.top hm) hv,ha,hc⟩

theorem eventual (hj : 3≤J) : ∃ H : ℕ, ∀ L : ℕ, H≤L → test J L=true := by
  obtain ⟨H,hH⟩ := Chain.eventual hj
  refine ⟨H+5*depth J+5*ports J^levels,fun L hL => ?_⟩
  have h := hH L (by omega)
  simp only [test,assess,select,Bool.and_eq_true,decide_eq_true_eq,checked]
  exact ⟨⟨⟨⟨by omega,le_trans (show 5*ports J^levels≤L by omega) Nat.lt_two_pow_self.le⟩,
    h.cap⟩,h.quality⟩,passes h.ready⟩

end
end WM.Gate
