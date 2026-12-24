import WeightedMatching.Cut.Growth

/-! Residual arcs can increase a rank by at most one.
There is no need to search the residual graph a second time. -/
namespace WM.Route.Cut
open Finset

abbrev Flux := Edge → ℤ
def flowOut (E : Edges) (f : Flux) (A : Verts) :=
  ∑ e ∈ E, f e * grad (indic A) e

structure Profile (V : Verts) (E : Edges) (d : Rank) (C : ℕ) (f : Flux) : Prop where
  pos : 0 < C
  closed : Closed V E
  limit : ∀ e ∈ E, |f e| ≤ (C:ℤ)
  forward : ∀ e ∈ E, f e < (C:ℤ) → d e.2.2 ≤ d e.2.1 + 1
  backward : ∀ e ∈ E, -(C:ℤ) < f e → d e.2.1 ≤ d e.2.2 + 1

variable {V : Verts} {E : Edges} {d : Rank} {C D b j k R : ℕ} {f : Flux} {m : Mass}

theorem Profile.single (g : Profile V E d C f) (j : ℕ) (e : Edge) (he : e ∈ E) :
    let A := layer V d j
    let B := layer V d (j+1) \ A
    (C:ℤ)*(if across A e then 1 else 0) ≤
      f e * grad (indic A) e + 2*C*((flag B e.2.1:ℤ)+flag B e.2.2) := by
  obtain ⟨hx,hy⟩ := g.closed e he
  obtain ⟨hl,hu⟩ := abs_le.mp (g.limit e he)
  have ha := g.forward e he
  have hb := g.backward e he
  by_cases hv : d e.2.1 ≤ j <;> by_cases hw : d e.2.2 ≤ j <;>
    simp [layer,flag,across,grad,indic,hx,hy,hv,hw]
  all_goals split_ifs <;> (try simp) <;> omega

theorem Profile.total (g : Profile V E d C f) (j : ℕ) :
    let A := layer V d j
    let B := layer V d (j+1) \ A
    (C:ℤ)*cut E A ≤ flowOut E f A + 2*C*volume (degree E) B := by
  dsimp only
  rw [cut_eq,← degree_sum,Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum,flowOut,
    ← sum_add_distrib]
  apply sum_le_sum
  intro e he
  push_cast
  simpa only [apply_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_add] using g.single j e he

theorem growth_num (C D b x y u : ℕ) (g : ℤ) (hc : 0 < C)
    (ha : (C:ℤ)*u ≤ g + 2*C*D*y) (hb : 2*b*g ≤ (C:ℤ)*x)
    (hu : x ≤ b*u) : x ≤ 4*b*D*y := by
  have hz : (C:ℤ)*x ≤ (C:ℤ)*(b*u) := by
    exact_mod_cast Nat.mul_le_mul_left C hu
  have hx : (C:ℤ)*x ≤ (C:ℤ)*(4*b*D*y) := by
    linarith only [hb,hz,mul_le_mul_of_nonneg_left ha (show (0:ℤ) ≤ b by omega)]
  exact Nat.le_of_mul_le_mul_left (by exact_mod_cast hx) hc

theorem Profile.grows (g : Profile V E d C f) (hd : Degrees V E m D)
    (hb : 2*b*flowOut E f (layer V d j) ≤ (C:ℤ)*volume m (layer V d j))
    (hs : volume m (layer V d j) ≤ b*cut E (layer V d j)) :
    volume m (layer V d j) + (4*b*D)*volume m (layer V d j) ≤
      (4*b*D)*volume m (layer V d (j+1)) := by
  let A := layer V d j
  let B := layer V d (j+1) \ A
  have ht := hd.total (A := B) (sdiff_subset.trans (layer_sub V d (j+1)))
  have ha : (C:ℤ)*cut E A ≤ flowOut E f A + 2*C*D*volume m B := by
    rw [mul_assoc (2*(C:ℤ)),← Nat.cast_mul]
    exact (g.total j).trans (by gcongr; exact_mod_cast ht)
  have he := growth_num C D b (volume m A) (volume m B) (cut E A) (flowOut E f A)
    g.pos ha hb hs
  have hu := volume_sub m (layer_mono V d (Nat.le_succ j))
  rw [← hu,Nat.mul_add]
  exact Nat.add_le_add_right he _

theorem Profile.sparse (g : Profile V E d C f) (hd : Degrees V E m D)
    (hD : 0 < D) (hb : 0 < b) (hk : volume m V < 2^k)
    (hi : 0 < volume m (layer V d 0)) (hR : 4*b*D*k ≤ R)
    (hout : ∀ j < R, 2*b*flowOut E f (layer V d j) ≤ (C:ℤ)*volume m (layer V d j)) :
    ∃ j < R, b*cut E (layer V d j) < volume m (layer V d j) := by
  by_contra! hn
  have hx := multiply (fun j => volume m (layer V d j))
    (fun _ _ h => volume_mono m (layer_mono V d h)) (4*b*D) k (by positivity)
    (fun j hj => g.grows hd (hout j (hj.trans_le hR)) (hn j (hj.trans_le hR)))
  have hh := (Nat.le_mul_of_pos_right (2^k) hi).trans
    (hx.trans (volume_mono m (layer_sub V d _)))
  omega

end WM.Route.Cut
