import WeightedMatching.Cut.Demand

/-! Bounds for supply and unconsumed slots, and selection of
a smaller side by probing just the last layer. -/
namespace WM.Route.Cut
open Finset

def Dominated (V : Verts) (m : Mass) (A : ℕ) (p : Mass) :=
  ∀ v ∈ V, p v ≤ A*m v

structure Range (V : Verts) (E : Edges) (m : Mass) (D b k R : ℕ) : Prop where
  degrees : Degrees V E m D
  positive : 0 < D
  ratio : 0 < b
  bound : volume m V < 2^k
  radius : 4*b*D*k ≤ R

structure Candidate (V : Verts) (E : Edges) (m : Mass) (b R : ℕ) (d : Rank) : Prop where
  light : 2*volume m (layer V d R) ≤ volume m V
  some : ∃ j < R, b*cut E (layer V d j) < volume m (layer V d j)

def choose (V : Verts) (m : Mass) (R : ℕ) (d e : Rank) :=
  if 2*volume m (layer V d R) ≤ volume m V then d else e

variable {x : Settings} {V U S : Verts} {E : Edges} {l : Source} {t : Slots} {s : State}
  {D A b R j k v : ℕ} {m p : Mass} {d e : Rank} {a : Token} {y : List Shipment}

theorem Dominated.sum (h : Dominated V m A p) (hs : S ⊆ V) :
    volume p S ≤ A*volume m S := by
  unfold volume
  rw [mul_sum]
  exact sum_le_sum fun _ hv => h _ (hs hv)

theorem Dominated.enough (h : Dominated V m A p)
    (hc : 2*b*A ≤ C) (hs : S ⊆ V) {u : ℤ} (hu : u ≤ (volume p S:ℤ)) :
    2*b*u ≤ (C:ℤ)*volume m S := by
  apply le_trans (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℤ) ≤ 2*b))
  have hh : 2*b*volume p S ≤ C*volume m S := by
    apply le_trans (Nat.mul_le_mul_left _ (h.sum hs))
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hc
  exact_mod_cast hh

theorem choose_light (h : Disjoint (layer V d R) (layer V e R)) (m : Mass) :
    2*volume m (layer V (choose V m R d e) R) ≤ volume m V := by
  have := volume_disjoint m (layer_sub _ _ _) (layer_sub _ _ _) h
  unfold choose; split <;> omega

theorem Candidate.smaller (h : Candidate V E m b R d) (hj : j ≤ R) :
    2*volume m (layer V d j) ≤ volume m V := by
  exact (Nat.mul_le_mul_left _ (volume_mono m (layer_mono V d hj))).trans h.light

theorem forward_lower (hl : Within V l) (h : Ok x V E l t s)
    (hs : Dominated V m A (freq l)) (j : ℕ) :
    (lost s).length ≤ A*volume m (layer V (high x s) j) := by
  have hp := lost_inside hl h
  have hh : Within (layer V (high x s) j) (lost s) :=
    fun _ ha => layer_mono _ _ (Nat.zero_le _) (hp _ ha)
  rw [← freq_total hh]
  apply le_trans _ (hs.sum (layer_sub _ _ _))
  apply sum_le_sum
  intro v _
  rw [start_count h]; omega

theorem backward_lower (h : Ok x V E l t s) (he : todo s = [])
    (hs : Dominated V m A (free x t)) (ht : l.length ≤ volume (free x t) V) (j : ℕ) :
    (lost s).length ≤ A*volume m (layer V (low x s) j) := by
  have hh := h.count
  rw [he,List.length_nil] at hh
  have hu := end_total h
  have h0 : (lost s).length ≤ volume (free x (room s)) (layer V (low x s) 0) := by
    rw [low_total h]; omega
  apply le_trans (h0.trans (volume_mono _ (layer_mono V (low x s) (Nat.zero_le j))))
  apply le_trans _ (hs.sum (layer_sub _ _ _))
  apply sum_le_sum
  intro v hv
  rw [end_count h (layer_sub _ _ _ hv)]; omega

theorem forward_cut (h : Ok x V E l t s) (g : Layout x V E) (hm : erase x = false)
    (hl : Within V l) (hs : Dominated V m A (freq l)) (hc : 2*b*A ≤ capacity x)
    (hr : Range V E m D b k R) (hn : 0 < (lost s).length) :
    ∃ j < R, b*cut E (layer V (high x s) j) < volume m (layer V (high x s) j) := by
  have hi := hn.trans_le (forward_lower hl h hs 0)
  apply (forward g h hm).sparse hr.degrees hr.positive hr.ratio hr.bound
    (Nat.pos_of_mul_pos_left hi) hr.radius
  exact fun _ _ => hs.enough hc (layer_sub _ _ _) (start_flux g h _)

theorem backward_cut (h : Ok x V E l t s) (g : Layout x V E) (hm : erase x = false)
    (he : todo s = []) (ht : l.length ≤ volume (free x t) V)
    (hs : Dominated V m A (free x t)) (hc : 2*b*A ≤ capacity x)
    (hr : Range V E m D b k R) (hn : 0 < (lost s).length) :
    ∃ j < R, b*cut E (layer V (low x s) j) < volume m (layer V (low x s) j) := by
  have hi := hn.trans_le (backward_lower h he hs ht 0)
  apply (backward g h hm).sparse hr.degrees hr.positive hr.ratio hr.bound
    (Nat.pos_of_mul_pos_left hi) hr.radius
  exact fun _ _ => hs.enough hc (layer_sub _ _ _) (end_flux g h (layer_sub _ _ _))

theorem residual_cut (h : Ok x V E l t s) (g : Layout x V E) (hm : erase x = false)
    (hl : Within V l) (he : todo s = []) (ht : l.length ≤ volume (free x t) V)
    (hs : Dominated V m A (freq l)) (hf : Dominated V m A (free x t))
    (hc : 2*b*A ≤ capacity x) (hr : Range V E m D b k R) (hR : R+R ≤ height x)
    (hn : 0 < (lost s).length) :
    let d := choose V m R (high x s) (low x s)
    Candidate V E m b R d ∧ ∀ j, (lost s).length ≤ A*volume m (layer V d j) := by
  have ha := forward_cut h g hm hl hs hc hr hn
  have hb := backward_cut h g hm he ht hf hc hr hn
  refine ⟨⟨choose_light (opposite x s hR V) m,?_⟩,?_⟩
  · unfold choose; split <;> assumption
  · unfold choose
    split
    · exact forward_lower hl h hs
    · exact backward_lower h he hf ht

theorem local_cut (h : Ok x V E l t s) (g : Layout x V E) (hm : erase x = false)
    (hl : Within V l) (hs : Dominated V (free x t) A (freq l)) (hc : 2*b*A ≤ capacity x)
    (hr : Range V E (free x t) D b k R) (hR : R ≤ height x)
    (ht : 2*l.length ≤ volume (free x t) V) (hn : 0 < (lost s).length) :
    Candidate V E (free x t) b R (high x s) :=
  ⟨(Nat.mul_le_mul_left _ (occupied h hR)).trans ht,forward_cut h g hm hl hs hc hr hn⟩

end WM.Route.Cut
