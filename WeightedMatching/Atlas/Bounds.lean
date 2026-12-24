import WeightedMatching.Atlas.Mass
namespace WM.Atlas
open Finset Scale
open Layer (Arc SetE L R)
open Canopy (height Ladder)
open Track (Scene)
noncomputable section

structure Format (n k : ℕ) (e : Arc) : Prop where
  key : Layer.key e<2^Ruler.digits n
  left : L e < 2^n
  right : R e < 2^n
  lower : 1/(Ruler.size k:ℝ)^5 ≤ e.2

structure Regular (n k : ℕ) (E : SetE) : Prop where
  keys : Keyed E
  data : ∀ e ∈ E, Format n k e

structure Bounded (n k m : ℕ) (w : ℝ) (E : SetE) : Prop extends Regular n k E where
  card : E.card ≤ m
  sum : Save.total E ≤ w

variable {n k m : ℕ} {E F : SetE} {e : Arc} {w : ℝ}
theorem digits_le (n : ℕ) : Ruler.digits n ≤ n := Nat.div_le_self .. 
theorem base_lt (n : ℕ) : 2^Ruler.digits n ≤ 2^n := Nat.pow_le_pow_right (by decide) (digits_le _)
theorem next_ge (n : ℕ) : 2^n ≤ 2^next n := Nat.pow_le_pow_right (by decide) (by unfold next; omega)
theorem Format.pos (h : Format n k e) : 0<e.2 := by
  have := Ruler.size_pos k; exact lt_of_lt_of_le (by positivity) h.lower
theorem Format.short (h : Format n k e) : Layer.key e < 2^n := h.key.trans_le (base_lt _)
theorem Format.copy (h : Format n k e) (hn : 1 ≤ n) (b : Vec ℕ) :
    Format (next n) k (Atlas.copy b e) := by
  refine ⟨?_,h.left.trans_le (next_ge _),h.right.trans_le (next_ge _),h.lower⟩
  rw [Chart.copy_key]
  have : 2^(n+1)≤2^Ruler.digits (next n) :=
    Nat.pow_le_pow_right (by decide) (by unfold Ruler.digits next; omega)
  rw [pow_succ] at this; have := h.short; omega
theorem Regular.pos (h : Regular n k E) : (net E).pos := fun _ he => (h.data _ he).pos
theorem Regular.sub (h : Regular n k E) (hf : F ⊆ E) : Regular n k F :=
  ⟨fun _ he _ hh => h.keys _ (hf he) _ (hf hh),fun _ he => h.data _ (hf he)⟩
theorem Regular.weight (h : Regular n k E) (hf : F ⊆ E) : Save.total F ≤ Save.total E :=
  sum_le_sum_of_subset_of_nonneg hf fun _ he _ => (h.data _ he).pos.le
theorem Bounded.sub (h : Bounded n k m w E) (hf : F ⊆ E) : Bounded n k m w F :=
  ⟨h.toRegular.sub hf,(card_le_card hf).trans h.card,(h.weight hf).trans h.sum⟩
theorem Bounded.upper (h : Bounded n k m w E) (he : e ∈ E) : e.2 ≤ w := by
  have ht := h.weight (singleton_subset_iff.mpr he)
  exact (by simpa [Save.total] using ht : e.2 ≤ Save.total E).trans h.sum
theorem Bounded.weaken (h : Bounded n k m w E) (hm : m ≤ m') (hw : w ≤ w') : Bounded n k m' w' E :=
  ⟨h.toRegular,h.card.trans hm,h.sum.trans hw⟩

namespace Chart
variable {C : Chart} {D : ℕ}
theorem Sound.regular (h : C.Sound) (hw : Ruler.Wide D C.n C.k) (hh : C.h=Canopy.height D)
    (hm : C.Marked F) (hf : Keyed F) (hk : ∀ e ∈ F, Layer.key e<2^Ruler.digits C.n)
    (hl : ∀ e ∈ F, 1/(Ruler.size C.k:ℝ)^5 ≤ e.2) (b : Vec ℕ) :
    Regular (next C.n) C.k (C.children F b) := by
  refine ⟨Chart.keys hm hf b,?_⟩
  intro e he
  rcases mem_union.mp he with he|he
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨hi,ht⟩ := mem_tree.mp hu
    have he : C.top < 2^next C.n := by rw [top,hh]; exact upper hw
    have hj : u < C.top := mem_range.mp hi
    have hv := in_grid.mp hi
    refine ⟨?_,hj.trans he,(h.father_bound hv (low C.n u)).trans_lt he,?_⟩
    · rw [arc_key]
      have ha := root_room hw; rw [← hh] at ha; unfold top at hj; omega
    · exact (h.fits hv (low C.n u)).bound.2.1 ht
  · obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    have hu : Format C.n C.k f := ⟨hk _ hf,(hm.fit _ hf).1,(hm.fit _ hf).2,hl _ hf⟩
    exact hu.copy (by have := hw.log; have := hw.address; omega) b
end Chart

def amplification (D : ℕ) : ℝ := 4*(height D:ℝ)+1
theorem child_bound {B : Layer.Base} {D N v : ℕ} {a : Scene} {p : Ladder} {x : Canopy.Device}
    (hx : Canopy.Valid B D n k N a p x v) (hm : (chart B D n k a p).Marked F)
    (hb : Bounded n k m w (a.H ∪ F)) (b : Vec ℕ) :
    Bounded (next n) k (height D*a.Z.card+F.card) (amplification D*w) ((chart B D n k a p).children F b) := by
  have hf := hb.toRegular.sub (subset_union_right (s₁:=a.H))
  have h := sound hx
  refine ⟨h.regular hx.wide rfl hm hf.keys (fun e he => (hf.data e he).key)
    (fun e he => (hf.data e he).lower) b,Chart.count h _ _,?_⟩
  exact (h.bound hm b).trans (mul_le_mul_of_nonneg_left hb.sum (by positivity))

end
end WM.Atlas
