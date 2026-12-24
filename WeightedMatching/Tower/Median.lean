import WeightedMatching.Tower.Theorem

/-! Total variation on numbered unit edges and the weighted median. -/
namespace WM.Tower
open Layer Route.Refine Route.Cut Finset
open Route (Verts Edges)
open Scale (Vec)
noncomputable section

def unitNet (J : Route.Edges) : Lift.Net Route.Edge ℕ :=
  ⟨J,⟨fun e => e.2.1,fun e => e.2.2⟩,fun _ => 1,fun _ => 0⟩
def cast (m : Mass) : Vec ℕ := fun v => m v
def edgeDiff (z : Vec ℕ) (e : Route.Edge) := |z e.2.1-z e.2.2|
def unitVar (J : Route.Edges) (z : Vec ℕ) := ∑ e ∈ J, edgeDiff z e

variable {J : Route.Edges} {m : Mass} {b : ℕ} {V S : Verts}

theorem unit_tv (J : Route.Edges) (z : Vec ℕ) : (unitNet J).tv z=unitVar J z := by
  simp [unitNet,Lift.Net.tv,Scale.norm,Tree.Ends.B,unitVar,edgeDiff]

theorem unit_indicator (J : Route.Edges) (S : Verts) :
    (unitNet J).tv (Scale.indicator S)=cut J S := by
  rw [unit_tv,unitVar,cut,border,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e.2.1 ∈ S <;> by_cases k : e.2.2 ∈ S <;>
    simp [Scale.indicator,across,edgeDiff,h,k]

theorem vol_cast (S : Verts) (m : Mass) : Expansion.volume S (cast m)=volume m S := by
  simp [Expansion.volume,cast,volume]

theorem unit_expands (he : Expands V J m b) :
    Expansion.Expands (unitNet J) V (cast m) (1/((b:ℝ)+1)) := by
  intro S hs hh
  rw [unit_indicator,vol_cast,div_mul_eq_mul_div,one_mul,
    div_le_iff₀ (by positivity : 0<(b:ℝ)+1),mul_comm]
  rw [Expansion.Small,vol_cast,vol_cast] at hh
  have hsmall : 2*volume m S ≤ volume m V := by exact_mod_cast hh
  have ha := he S hs
  rw [min_eq_left (show volume m S ≤ volume m (V \ S) by
    have := volume_sub m hs; omega)] at ha
  have := ha.trans (Nat.mul_le_mul_right (cut J S) (Nat.le_succ b))
  exact_mod_cast this

theorem median (hc : Closed V J) (he : Expands V J m b) (z : Vec ℕ) :
    ∃ a, (∑ v ∈ V, (m v:ℝ)*|z v-a|) ≤ ((b:ℝ)+1)*unitVar J z := by
  have hp : ∀ v ∈ V, 0 ≤ cast m v := fun _ _ => Nat.cast_nonneg _
  obtain ⟨a,ha⟩ := Expansion.existence hp z
  have ht := Expansion.deviation (G:=unitNet J) hc (unit_expands he) hp ha
  rw [unit_tv,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity : 0<(b:ℝ)+1),mul_comm] at ht
  exact ⟨a,ht⟩

end
end WM.Tower
