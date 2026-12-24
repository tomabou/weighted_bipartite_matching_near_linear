import WeightedMatching.Chain.Geometry
import WeightedMatching.Chain.Programs
namespace WM.Chain
open Stage (Limits Fees)
open Growth (Level)
noncomputable section

def levels := 16
def depth (J : ℕ) := J*levels
def K (J L : ℕ) := Sizing.root (depth J) L^34
def n (L : ℕ) := 128*L
def bits (L : ℕ) := 4^(levels+1)*n L+3
def ports (J : ℕ) := Cable.width (Canopy.height (depth J))
def top (J L : ℕ) : Limits :=
  ⟨n L,L,2^L,5*(Ruler.size L:ℝ),bits L,ports J,0,levels⟩
def rate (J L : ℕ) := fees (depth J) J levels (top J L)
def error (J L : ℕ) := loss (depth J) J levels (top J L)
def data (J L : ℕ) := params (depth J) J levels (req (top J L))
def system (J : ℕ) := impl (depth J) levels
def holds (J L : ℕ) := inv (depth J) J levels (top J L)

structure Good (J L : ℕ) : Prop where
  large : 16≤L
  ready : Ready (depth J) J levels (top J L)
  quality : error J L≤K J L
  cap : K J L≤2^L

variable {J L : ℕ}

theorem pow_bound {D : ℕ} (hd : 0<D) : Growth.Bound D D (fun k => 2^k) :=
  (Growth.Bound.rootPow D D).mono fun k => (Sizing.power hd k).le

theorem geometry (h : 1≤J) : Geometry (depth J) J levels (top J) := by
  have hd : 0<depth J := by unfold depth levels; omega
  exact ⟨⟨fun _ => rfl,(Growth.Bound.log _).times 128,
    (pow_bound hd).cast (Nat.le_succ _)⟩,fun _ => le_rfl,fun _ => le_rfl,
    fun _ => Nat.zero_add _,fun _ => rfl,⟨5,fun L => by simp [top]⟩⟩

theorem cost_bounds (h : 1≤J) : Growth.Costs (depth J) J levels (rate J) :=
  Growth.fees (geometry h).toLevel
theorem error_bound (h : 1≤J) : Growth.Bound (depth J) 33 (error J) :=
  Growth.lossBound (geometry h).toLevel
theorem K_bound (J : ℕ) : Growth.Bound (depth J) 34 (K J) := Growth.Bound.rootPow _ _
theorem K_pos (J L : ℕ) : 0<K J L := pow_pos (Sizing.root_pos ..) _

theorem eventual (h : 3≤J) : ∃ H : ℕ, ∀ L : ℕ, H≤L → Good J L := by
  have hj : 1≤J := by omega
  have hd : 35 ≤ depth J := by unfold depth levels; omega
  obtain ⟨u,hu⟩ := (geometry hj).ready (by omega) (by unfold depth levels; omega)
  obtain ⟨v,hv⟩ := (error_bound hj).eventual (by omega)
  obtain ⟨w,hw⟩ := (K_bound J).compare (by omega) (p:=1) (q:=1) (by omega)
  refine ⟨16+u+v+w,fun L hL => ⟨by omega,hu L (by omega),?_,?_⟩⟩
  · apply (hv L (by omega)).trans
    rw [K,Sizing.root,Sizing.exponent,← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · simpa only [pow_one] using hw L (by omega)

theorem Good.spec (h : Good J L) :
    Stage.Spec (top J L) (rate J L) (error J L) (system J) (data J L) (holds J L) :=
  Chain.spec h.ready
theorem Good.room (_h : Good J L) : Cable.room (bits L) (n L) := by
  have := Nat.mul_le_mul_right (n L) (Nat.le_self_pow (Nat.succ_ne_zero levels) 4)
  exact Nat.add_le_add_right this _

/-- For L divisible by 16, the actual period is between the manuscript's
period and a fixed multiple of it. -/
theorem period_bounds (h : 1≤J) (L r : ℕ) :
    (2^(L/16))^r ≤ term (depth J) J r L ∧
    term (depth J) J r L ≤ (2^(5*J))^r*(2^(L/16))^r := by
  have hj : 0<depth J := by unfold depth levels; omega
  have h₁ : L<Sizing.exponent (depth J) L*(J*16) := Sizing.exponent_large hj L
  have h₂ : L/depth J*(J*16) ≤ L := Nat.div_mul_le_self ..
  rw [← mul_assoc] at h₁ h₂
  have ha := (Nat.div_lt_iff_lt_mul (show 0<16 by decide)).mpr h₁
  have hb := (Nat.le_div_iff_mul_le (show 0<16 by decide)).mpr h₂
  rw [term,Sizing.root,pow_mul,← mul_pow,← pow_add,← pow_mul 2 (Sizing.exponent (depth J) L) J]
  apply And.intro <;> apply Nat.pow_le_pow_left <;> apply Nat.pow_le_pow_right (by decide)
  · exact ha.le
  · unfold Sizing.exponent; rw [add_mul]; omega
end
end WM.Chain
