import WeightedMatching.Tower.Capacity
namespace WM.Tower
open Layer Route.Refine Route.Cut Finset
open Route (Verts)
open Scale (Vec)
noncomputable section

def factor (a : Route.Block.Setup) := deficit a/a.θ+2
def cost (X : Verts) (H : SetE) (r s : Owners) (z y : Vec ℕ) :=
  ∑ i ∈ names X r, boundary H (fiber X r i)*gap z y s i

variable {B : Base} {G : Model} {H F : SetE} {r s : Owners} {x : Layer.State}

theorem error_eq (H : SetE) (r : Owners) (z : Vec ℕ) :
    error H r z=∑ e ∈ H, e.2*|z (r (L e))-z (r (R e))| := by
  rw [error,active,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : r (L e)=r (R e) <;> simp [h]

theorem nonneg (hs : H ⊆ B.E) (r : Owners) (z : Vec ℕ) : 0 ≤ error H r z := by
  rw [error_eq]
  exact sum_nonneg fun _ he => mul_nonneg (B.pos _ (hs he)).le (abs_nonneg _)

theorem contraction (hs : H ⊆ B.E) (r s : Owners) (z y : Vec ℕ) :
    error H (s ∘ r) y ≤ error H r z+
      ∑ v ∈ names B.X r, load (active H (s ∘ r)) r v*gap z y s v := by
  rw [load_sum ((active_sub _ _).trans hs)]
  have hu : error (active H (s ∘ r)) r z ≤ error H r z := by
    rw [error_eq,error_eq]
    exact sum_le_sum_of_subset_of_nonneg (active_sub ..) fun _ he _ =>
      mul_nonneg (B.pos _ (hs he)).le (abs_nonneg _)
  apply le_trans _ (add_le_add_right hu _)
  rw [error_eq (active H _),← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (B.pos _ (hs (active_sub _ _ he))).le
  let a := r (L e)
  let b := r (R e)
  change |y (s a)-y (s b)| ≤ |z a-z b|+(|z a-y (s a)|+|z b-y (s b)|)
  linarith [abs_sub_le (y (s a)) (z a) (y (s b)),abs_sub_le (z a) (z b) (y (s b)),
    abs_sub_comm (z a) (y (s a))]

theorem total_cost (hs : H ⊆ G.E) (r s : Owners) (z y : Vec ℕ) :
    cost G.X H r s z y ≤ total G H r s z y := by
  refine sum_le_sum fun v _ => ?_
  rw [← weight_eq hs]
  exact mul_le_mul_of_nonneg_right (weight_le hs r s v) (abs_nonneg _)
theorem total_outer (hs : H ⊆ G.E) (r s : Owners) (z y : Vec ℕ) :
    G.a.θ*(∑ v ∈ names G.X r, load (active H (s ∘ r)) r v*gap z y s v) ≤ total G H r s z y := by
  rw [mul_sum]; refine sum_le_sum fun v _ => ?_
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (outer_le hs r s v) (abs_nonneg _)

theorem factor_le (a : Route.Block.Setup) :
    (a.θ:ℝ)+deficit a ≤ a.θ*(factor a:ℝ) := by
  have hd := Nat.div_add_mod (deficit a) a.θ
  have hm := Nat.mod_lt (deficit a) a.ok.factor
  exact_mod_cast (show a.θ+deficit a ≤ a.θ*(factor a) from by
    rw [factor,mul_add]; omega)

theorem extend_one (hr : Rep G H r s x) (hs : H ⊆ G.E) (z : Vec ℕ) :
    ∃ y, cost G.X H r s z y ≤ (deficit G.a:ℝ)*error H r z ∧
      error H (s ∘ r) y ≤ (factor G.a:ℝ)*error H r z := by
  obtain ⟨y,hy⟩ := parts hr hs z
  refine ⟨y,(total_cost hs r s z y).trans hy,?_⟩
  apply (mul_le_mul_iff_right₀ (show (0:ℝ)<G.a.θ by exact_mod_cast G.a.ok.factor)).mp
  apply le_trans (mul_le_mul_of_nonneg_left (contraction hs r s z y) (Nat.cast_nonneg G.a.θ))
  rw [mul_add,← mul_assoc (G.a.θ:ℝ) (factor G.a:ℝ)]
  apply le_trans (add_le_add_left ((total_outer hs r s z y).trans hy) _)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (factor_le _) (nonneg hs _ _)

end
end WM.Tower
