import WeightedMatching.Tower.Parts
namespace WM.Tower
open Layer Route.Refine Route.Cut Finset
open Route (Verts)
open Scale (Vec)
noncomputable section

def boundary (H : SetE) (S : Verts) :=
  ∑ e ∈ H, e.2*|Scale.indicator S (L e)-Scale.indicator S (R e)|
def load (F : SetE) (r : Owners) (v : ℕ) := ∑ e ∈ F, e.2*(hits r e v:ℝ)
def weight (H : SetE) (r : Owners) := load (active H r) r

variable {B : Base} {G : Model} {H F : SetE} {r s : Owners} {x : Layer.State} {i : ℕ}

theorem weight_eq (hs : H ⊆ B.E) (r : Owners) (v : ℕ) :
    weight H r v=boundary H (fiber B.X r v) := by
  rw [weight,load,active,sum_filter,boundary]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨hu,hw⟩ := B.ends _ (hs he)
  by_cases h1 : r (L e)=v <;> by_cases h2 : r (R e)=v <;>
    by_cases h3 : r (L e)=r (R e) <;>
    simp [hits,Scale.indicator,hu,hw,h1,h2,h3] <;> omega

theorem load_sum (hs : F ⊆ B.E) (r : Owners) (p : Vec ℕ) :
    (∑ v ∈ names B.X r, load F r v*p v)=
    ∑ e ∈ F, e.2*(p (r (L e))+p (r (R e))) := by
  simp only [load,sum_mul]
  rw [sum_comm]; refine sum_congr rfl fun e he => ?_
  obtain ⟨hu,hw⟩ := B.ends _ (hs he)
  simp only [hits,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_add,add_mul,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_add_distrib]
  simp [name r hu,name r hw]

theorem degrees_at (hs : F ⊆ G.E) (r : Owners) (v : ℕ) :
    Layer.degree F ones r v ≤ volume G.weight (fiber G.X r v) := by
  rw [G.weight_eq,hits_sum]
  apply le_trans _ (Nat.le_add_left _ _)
  refine le_trans (degree_mono ones r hs v) (sum_le_sum fun e he => ?_)
  obtain ⟨hu,hw⟩ := G.ends _ he
  simp [hits,flag,hu,hw]
theorem load_le (hs : F ⊆ G.E) (r : Owners) (v : ℕ) :
    load F r v ≤ ((Layer.degree F G.copies r v:ℝ) + volume G.weight (fiber G.X r v))*G.τ := by
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr (degrees_at hs r v)) _) G.scale.le)
  simp only [Layer.degree,Nat.cast_sum,← sum_add_distrib,sum_mul,load]
  refine sum_le_sum fun e he => ?_
  apply le_trans (mul_le_mul_of_nonneg_right (G.enough_copies (hs he)).le (Nat.cast_nonneg _))
  simp only [Layer.ones,Nat.cast_mul,Nat.cast_one]; apply le_of_eq; ring

theorem weight_le (hs : H ⊆ G.E) (r s : Owners) (v : ℕ) :
    weight H r v ≤ (measure G H r s v:ℝ)*G.τ := by
  refine (load_le ((active_sub H r).trans hs) r v).trans (mul_le_mul_of_nonneg_right ?_ G.scale.le)
  have := Nat.le_mul_of_pos_left (volume G.weight (fiber G.X r v)) G.a.ok.factor
  unfold measure Model.pad; exact_mod_cast (by omega :
    Layer.degree (active H r) G.copies r v + volume G.weight (fiber G.X r v) ≤ _)

theorem outer_le (hs : H ⊆ G.E) (r s : Owners) (v : ℕ) :
    G.a.θ * load (active H (s ∘ r)) r v ≤ (measure G H r s v:ℝ)*G.τ := by
  apply le_trans (mul_le_mul_of_nonneg_left (load_le ((active_sub H (s ∘ r)).trans hs) r v)
    (Nat.cast_nonneg G.a.θ))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ G.scale.le
  unfold measure Model.pad
  push_cast
  rw [mul_add]; linarith [Nat.cast_nonneg (α:=ℝ) (Layer.degree (active H r) G.copies r v)]

end
end WM.Tower
