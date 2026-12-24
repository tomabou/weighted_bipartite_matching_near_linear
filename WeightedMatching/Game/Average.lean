import WeightedMatching.Game.Match
import WeightedMatching.Game.Scalar

namespace WM.Route.Game
open Greedy (Pair)
open Finset
noncomputable section

abbrev Dist := ℕ → ℝ
abbrev Rows := ℕ → Dist
def initial (v i : ℕ) : ℝ := if v = i then 1 else 0
def avg (p q : Dist) : Dist := fun i => (p i + q i)/2
def mix (p : Rows) : Links → Rows
  | [],v => p v
  | a::l,v => if v = a.1 ∨ v = a.2 then avg (p a.1) (p a.2) else mix p l v

structure Law (V : Verts) (p : Dist) : Prop where
  nonneg : ∀ i ∈ V, 0 ≤ p i
  sum : ∑ i ∈ V, p i = 1

def System (V : Verts) (p : Rows) := ∀ v ∈ V, Law V (p v)
def mismatch (A : Verts) (v i : ℕ) := if cross A (v,i) then (1:ℝ) else 0
def loss (V A : Verts) (v : ℕ) (p : Dist) := ∑ i ∈ V, mismatch A v i * p i
def error (V A : Verts) (p : Rows) := ∑ v ∈ V, loss V A v (p v)
def value (V : Verts) (k : ℕ) (p : Dist) := ∑ i ∈ V, score (2*k) (p i)
def potential (V : Verts) (k : ℕ) (p : Rows) := ∑ v ∈ V, value V k (p v)

variable {V A : Verts} {p q : Dist} {z : Rows} {m : Links} {a : Link} {v i k : ℕ}

theorem mix_eq (h : (ends m).Nodup) (ha : a ∈ m) (hv : v = a.1 ∨ v = a.2) (p : Rows) :
    mix p m v = avg (p a.1) (p a.2) := by
  induction m with
  | nil => contradiction
  | cons b m ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · rw [mix,if_pos hv]
    · rw [ends,List.map_cons,List.map_cons,List.cons_append] at h
      have hh := (List.perm_middle (l₁ := m.map Prod.fst) (a := b.2)
        (l₂ := m.map Prod.snd)).cons b.1
      have hn := hh.nodup h
      obtain ⟨h₁,ht⟩ := List.nodup_cons.mp hn
      obtain ⟨h₂,ht⟩ := List.nodup_cons.mp ht
      have hx : v ∈ ends m := by
        rcases hv with he|he
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ha,he.symm⟩)
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ha,he.symm⟩)
      have hb : ¬ (v = b.1 ∨ v = b.2) := by
        rintro (rfl | rfl)
        · exact h₁ (List.mem_cons_of_mem _ hx)
        · exact h₂ hx
      rw [mix,if_neg hb]; exact ih ht ha

theorem initial_law (V : Verts) : System V initial := by
  intro v hv
  exact ⟨fun _ _ => by unfold initial; split <;> norm_num, by simp [initial,hv]⟩

theorem Law.le_one (h : Law V p) (hi : i ∈ V) : p i ≤ 1 :=
  (single_le_sum h.nonneg hi).trans h.sum.le

theorem Law.mean (hp : Law V p) (hq : Law V q) : Law V (avg p q) := by
  refine ⟨fun i hi => div_nonneg (add_nonneg (hp.nonneg i hi) (hq.nonneg i hi)) (by norm_num),?_⟩
  simp only [avg,div_eq_mul_inv,← sum_mul,sum_add_distrib,hp.sum,hq.sum]
  norm_num

theorem System.mix (h : System V z) (hc : Covers V m) : System V (Game.mix z m) := by
  intro v hv
  obtain ⟨e,he,hh⟩ := (hc.mem v).mp hv
  rw [mix_eq hc.nodup he hh]
  exact (h _ (hc.inside _ he).1).mean (h _ (hc.inside _ he).2)

theorem initial_error (V A : Verts) : error V A initial = 0 := by
  simp [error,loss,mismatch,cross,initial]

theorem Law.loss_pos (h : Law V p) (A : Verts) (v : ℕ) : 0 ≤ loss V A v p := by
  apply sum_nonneg
  intro i hi
  have := h.nonneg i hi
  unfold mismatch; split <;> simp [this]

theorem loss_mean (V A : Verts) (v : ℕ) (p q : Dist) :
    loss V A v (avg p q) = (loss V A v p + loss V A v q)/2 := by
  simp only [loss,avg,← mul_assoc,div_eq_mul_inv,← sum_mul,mul_add,sum_add_distrib]

theorem same_loss (V : Verts) (p : Dist) (h : ¬cross A a) :
    loss V A a.1 p = loss V A a.2 p := by
  have he : decide (a.1 ∈ A) = decide (a.2 ∈ A) := by simpa [cross] using h
  simp only [loss,mismatch,cross,he]

theorem opposite_loss (hp : Law V p) (h : cross A a) :
    loss V A a.1 p + loss V A a.2 p = 1 := by
  rw [loss,loss,← sum_add_distrib,← hp.sum]
  apply sum_congr rfl
  intro i _
  by_cases hv : a.1 ∈ A <;> by_cases hw : a.2 ∈ A <;> by_cases hi : i ∈ A <;>
    simp [cross,mismatch,hv,hw,hi] at h ⊢

theorem loss_change (hp : Law V p) (hq : Law V q) (A : Verts) (a : Link) :
    loss V A a.1 (avg p q) + loss V A a.2 (avg p q) ≤
      loss V A a.1 p + loss V A a.2 q + (if cross A a then (1:ℝ) else 0) := by
  split
  · next h =>
    rw [opposite_loss (hp.mean hq) h]
    linarith only [hp.loss_pos A a.1,hq.loss_pos A a.2]
  · next h =>
    rw [loss_mean,loss_mean,same_loss V p h,same_loss V q h]; linarith

theorem error_change (h : System V z) (hc : Covers V m) (A : Verts) :
    error V A (mix z m) ≤ error V A z + cost m A := by
  rw [error,error,hc.sum,hc.sum,cost_cast,← List.sum_map_add]
  apply List.sum_le_sum
  intro e he
  rw [mix_eq hc.nodup he (.inl rfl),mix_eq hc.nodup he (.inr rfl)]
  exact loss_change (h _ (hc.inside _ he).1) (h _ (hc.inside _ he).2) A e

end
end WM.Route.Game
