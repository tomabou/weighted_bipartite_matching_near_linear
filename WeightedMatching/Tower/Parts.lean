import WeightedMatching.Tower.Median
namespace WM.Tower
open Layer Route.Refine Route.Cut Finset
open Route (Verts Block.World Block.Setup)
open Scale (Vec)
noncomputable section

def deficit (a : Route.Block.Setup) : ℕ := Route.Repair.quality a.p a.d+1
def measure (G : Model) (H : SetE) (r s : Owners) (v : ℕ) :=
  G.pad r v+(Layer.degree (active H r) G.copies r v+
    G.a.θ*Layer.degree (active H (s ∘ r)) G.copies r v)
def error (H : SetE) (r : Owners) (z : Vec ℕ) :=
  ∑ e ∈ active H r, e.2*|z (r (L e))-z (r (R e))|
def gap (z y : Vec ℕ) (s : Owners) (v : ℕ) := |z v-y (s v)|
def total (G : Model) (H : SetE) (r s : Owners) (z y : Vec ℕ) :=
  ∑ v ∈ names G.X r, (measure G H r s v:ℝ)*G.τ*gap z y s v

variable {G : Model} {H : SetE} {r s : Owners} {x : Layer.State} {i : ℕ}

theorem measure_bound (hs : H ⊆ G.E) (r s : Owners) (v : ℕ) :
    measure G H r s v = (G.world r H).pad v + Route.Shard.full
      (G.world r H).J ((G.world r H).partOf s (s v)) G.a.θ v := by
  rw [Route.Shard.full,external_eq (Model.world_closed hs r),G.outside_eq,
    Model.degree_units ((active_sub _ _).trans hs)]
  have he := Model.degree_units ((active_sub H r).trans hs) r v
  simp only [Model.world,he,measure]
theorem part_median (hr : Rep G H r s x) (hs : H ⊆ G.E)
    (hi : i ∈ names (names G.X r) s) (z : Vec ℕ) :
    let b := G.world r H
    ∃ a, (∑ v ∈ b.partOf s i, (measure G H r s v:ℝ)*|z v-a|) ≤
      (deficit G.a:ℝ)*unitVar (induced b.J (b.partOf s i)) z := by
  have hx : i < x.2.1 := mem_range.mp (hr.board.names ▸
    (show i ∈ names (G.world r H).V s from hi))
  obtain ⟨m,hv,he⟩ := hr.board.rows _ hx
  obtain ⟨a,ha⟩ := median (induced_closed _ _) (he (by simp)) z
  refine ⟨a,le_trans (sum_le_sum (g:=fun v => (m v:ℝ)*|z v-a|) fun v hm =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (abs_nonneg _)) ?_⟩
  · rw [measure_bound hs,(mem_fiber.mp hm).2]
    exact hv.guard _ hm
  · simpa only [deficit,Nat.cast_add,Nat.cast_one] using ha

theorem unit_error (hs : H ⊆ G.E) (r : Owners) (z : Vec ℕ) :
    G.τ*unitVar (G.world r H).J z ≤ error H r z := by
  rw [unitVar,Model.world,Model.units_sum ((active_sub _ _).trans hs),mul_sum]
  refine sum_le_sum fun e he => ?_
  simp only [edgeDiff,Model.unit,sum_const,card_range,nsmul_eq_mul]
  rw [← mul_assoc,mul_comm G.τ]
  exact mul_le_mul_of_nonneg_right (G.copies_le (hs (active_sub _ _ he))) (abs_nonneg _)

theorem unit_internal (hs : H ⊆ G.E) (r s : Owners) (z : Vec ℕ) :
    let b := G.world r H
    (∑ i ∈ names b.V s, unitVar (induced b.J (b.partOf s i)) z) ≤ unitVar b.J z := by
  simp only [unitVar,inside_sum (Model.world_closed hs r)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)

theorem parts (hr : Rep G H r s x) (hs : H ⊆ G.E) (z : Vec ℕ) :
    ∃ y, total G H r s z y ≤ (deficit G.a:ℝ)*error H r z := by
  let b := G.world r H
  choose! y hy using fun i (hi : i ∈ names b.V s) => part_median hr hs hi z
  refine ⟨y,?_⟩
  have hu : (∑ v ∈ b.V, (measure G H r s v:ℝ)*gap z y s v) ≤
      (deficit G.a:ℝ)*unitVar b.J z := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (unit_internal hs r s z) (Nat.cast_nonneg _))
    rw [← sum_fiberwise_of_maps_to (t:=names b.V s) (fun _ hv => name s hv)
      (fun v => (measure G H r s v:ℝ)*gap z y s v),mul_sum]
    refine sum_le_sum fun i hi => le_trans ?_ (hy _ hi)
    refine sum_le_sum fun v hv => ?_
    rw [gap,(mem_filter.mp hv).2]
  apply le_trans _ (mul_le_mul_of_nonneg_left (unit_error hs r z) (Nat.cast_nonneg _))
  rw [mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu G.scale.le)
  rw [mul_sum]; exact sum_le_sum fun _ _ => by apply le_of_eq; ring
end
end WM.Tower
