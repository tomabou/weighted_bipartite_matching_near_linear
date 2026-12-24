import WeightedMatching.Wire.Signal
import WeightedMatching.Batch.Motion

/-! From bounded fan-in to a fixed family of forests. Number levels
outwards from the outputs. Low digits choose the links nearest the
outputs. Consequently an injection at height d uses just the first b^d
forests, including one forest for a direct injection. -/
namespace WM.Wire
open Batch
noncomputable section

abbrev Fan (W : Type) := ℕ → ℕ → ℕ → ℕ × W
variable {W : Type}

def select (b : ℕ) (D : Fan W) (c : ℕ) : Config W :=
  fun h j => D h j ((c / b^h)%b)

def above (D : Fan W) : Fan W := fun k => D (k+1)

def spread (b : ℕ) (D : Fan ℝ) : ℕ → Signal ℕ → Signal ℕ
  | 0, x => x
  | d+1, x => fun j =>
    Tick.total (Finset.range b) fun k =>
      let p := D 0 j k
      Tick.mul p.2 (spread b (above D) d x p.1)

def travel (C : Config ℝ) (d : ℕ) (x : Signal ℕ) (j : ℕ) : Tick :=
  let p := route C d j
  Tick.mul p.2 (x p.1)

theorem block_sum (u b : ℕ) (f : ℕ → ℝ) :
    (∑ c ∈ Finset.range (u*b), f c) =
    ∑ i ∈ Finset.range b, ∑ j ∈ Finset.range u, f (i+b*j) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih]
    simp only [Finset.sum_range_succ,Finset.sum_add_distrib,Nat.mul_comm b u,
      Nat.add_comm (u*b)]

theorem total_blocks (u b : ℕ) (f : ℕ → Tick) :
    Tick.total (Finset.range (u*b)) f =
      Tick.total (Finset.range b) (fun i => Tick.total (Finset.range u) fun j => f (i+b*j)) := by
  simp only [Tick.total, block_sum u b]

theorem mul_total {ι : Type} (a : ℝ) (F : Finset ι) (t : ι → Tick) :
    Tick.total F (fun i => Tick.mul a (t i)) = Tick.mul a (Tick.total F t) := by
  simp only [Tick.mul,Tick.total,Finset.mul_sum]

theorem travel_next (b i : ℕ) (hi : i < b) (c : ℕ) (D : Fan ℝ) (d : ℕ) (x : Signal ℕ) (j : ℕ) :
    travel (select b D (i+b*c)) (d+1) x j =
      Tick.mul (D 0 j i).2 (travel (select b (above D) c) d x (D 0 j i).1) := by
  have hb : 0 < b := Nat.zero_lt_of_lt hi
  have he : (fun k => select b D (i+b*c) (k+1)) = select b (above D) c := by
    funext k v
    simp only [select,above,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt hi,zero_add]
  have h0 : select b D (i+b*c) 0 j = D 0 j i := by
    simp only [select,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  simp only [travel,route,he,h0,Tick.mul,abs_mul,mul_assoc]

theorem paths (b : ℕ) (D : Fan ℝ) (d : ℕ) (x : Signal ℕ) (j : ℕ) :
    Tick.total (Finset.range (b^d)) (fun c => travel (select b D c) d x j) =
      spread b D d x j := by
  induction d generalizing j D with
  | zero =>
    simp only [pow_zero,Tick.total,Finset.sum_range_one,travel,route,Tick.mul,abs_one,
      one_mul,spread]
  | succ d ih =>
    rw [pow_succ,total_blocks,spread]
    have h : ∀ i ∈ Finset.range b,
        Tick.total (Finset.range (b^d)) (fun c => travel (select b D (i+b*c)) (d+1) x j) =
          Tick.mul (D 0 j i).2 (spread b (above D) d x (D 0 j i).1) := by
      intro i hi
      simp only [travel_next _ _ (Finset.mem_range.mp hi),mul_total,ih]
    unfold Tick.total
    congr 1
    · exact Finset.sum_congr rfl (fun i hi => congrArg Tick.net (h i hi))
    · exact Finset.sum_congr rfl (fun i hi => congrArg Tick.mass (h i hi))

def pulse (b : ℕ) (D : Fan ℝ) (d : ℕ) (x : Signal ℕ) : ArrayT ℕ ℕ :=
  fun j c => if c < b^d then travel (select b D c) d x j else Tick.zero

theorem pulse_total (b : ℕ) (hb : 0 < b) (D : Fan ℝ) {l d : ℕ}
    (hd : d ≤ l) (x : Signal ℕ) (j : ℕ) :
    Tick.total (Finset.range (b^l)) (pulse b D d x j) = spread b D d x j := by
  rw [← paths b D d x j]
  have hsub := Finset.range_mono (Nat.pow_le_pow_right hb hd)
  have hh (p : Tick → ℝ) (hp : p Tick.zero = 0) :
      (∑ c ∈ Finset.range (b^l), p (pulse b D d x j c)) =
      ∑ c ∈ Finset.range (b^d), p (travel (select b D c) d x j) := by
    rw [← Finset.sum_subset hsub (f := fun c => p (pulse b D d x j c))
      (fun i _ hi => by simp [pulse,mt Finset.mem_range.mpr hi,hp])]
    exact Finset.sum_congr rfl fun i hi => by rw [pulse,if_pos (Finset.mem_range.mp hi)]
  exact congrArg₂ Tick.mk (hh Tick.net rfl) (hh Tick.mass rfl)

end
end WM.Wire
