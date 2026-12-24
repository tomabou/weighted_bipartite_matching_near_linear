import WeightedMatching.Protect.Bounds
import WeightedMatching.Protect.Jump

namespace WM.Protect
open Scale Robust Lift Expansion Machine Trie Tree
noncomputable section
abbrev State := ℝ × Trie.T ℝ

def start (F : UnitPrice) (x : Phase) : State :=
  let t := initial (2^x.1.1.2.1) x.2.2
  (t,quoteAt F (x,t))

def next (F : UnitPrice) (x : Phase) (s : State) : State :=
  let t := s.1/2
  (t,jump ((x,t),s.2,quoteAt F (x,t)))

def compute (F : UnitPrice) (x : Phase) :=
  (((next F x)^[8*x.1.1.2.1]) (start F x)).2

variable {ι : Type} {G : Net ι ℕ} {l : List ι} {vs : VS} {n L N k A C : ℕ}
  {T θ : ℝ} {F : UnitPrice} {p : Code ℝ F}

structure StateOk (G : Net ι ℕ) (vs : VS) (n L k A : ℕ) (T θ : ℝ) (j : ℕ) (s : State) : Prop where
  pos : 0 < s.1
  stage : 2^j*s.1 = initial (2^L) T
  valid : Chain G (scaled G T) A k j s.1 (price n s.2)
  size : ∀ v ∈ vs.toFinset, |price n s.2 v|+2*s.1 ≤ (2^L:ℝ)^2*θ+2*initial (2^L) T

variable [DecidableEq ι] (h : Data G l vs n L N k) (key : ι → ℕ) (hu : UnitBound p n L A C)
    (hs : Safe (2^L) θ T) (he : ∀ e ∈ G.E, |G.c e| ≤ θ)
include h hu hs he

theorem init_ok : StateOk G vs n L k A T θ 0 (start F (job G l vs key n L N k A,θ,T)) := by
  have ht := hs.pos (by positivity)
  have ht' : 0 < initial (2^L) T := by unfold initial; positivity
  obtain ⟨hc,hb⟩ := h.quoted key hu ht ht' hs.1.le he
  refine ⟨ht',by simp [start,job],.start ht' ?_ hc,
    fun v hv => add_le_add (hb v hv) le_rfl⟩
  intro e hx
  change 1/initial (2^L) T ≤ scaled G T e
  rw [scaled,initial,← div_div]
  exact div_le_div_of_nonneg_right (h.size.lower _ hx) ht.le

theorem next_ok {j : ℕ} (hj : j < 8*L) {s : State} (h₀ : StateOk G vs n L k A T θ j s) :
    StateOk G vs n L k A T θ (j+1) (next F (job G l vs key n L N k A,θ,T) s) := by
  let t := s.1/2
  have ht := hs.pos (by positivity)
  have ht' : 0 < t := half_pos h₀.pos
  have eq : 2*t = s.1 := by unfold t; ring
  obtain ⟨hc,hb⟩ := h.quoted key hu ht ht' hs.1.le he
  have hv := h₀.valid
  rw [← eq] at hv
  have hd := h₀.stage
  rw [← eq] at hd
  obtain ⟨hz,hq⟩ := jump_step h key θ ht ht'
    (fun v hmem => hs.grid rfl h.bits hj.le (by positivity) hd
      (by rw [eq]; exact h₀.size _ hmem) (hb _ hmem)) hv hc
  refine ⟨ht',?_,hz,?_⟩
  · change 2^(j+1)*t = _
    rw [pow_succ,mul_assoc,hd]
  · intro v hm
    exact move_limit (t := t) (hq v hm) (by rw [eq]; exact h₀.size v hm)

theorem compute_ok :
    Trial G k A L (2^L) T (price n (compute F (job G l vs key n L N k A,θ,T))) := by
  let x := (job G l vs key n L N k A,θ,T)
  have hi : ∀ j ≤ 8*L, StateOk G vs n L k A T θ j ((next F x)^[j] (start F x)) := by
    intro j hj
    induction j with
    | zero => exact init_ok h key hu hs he
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact next_ok h key hu hs he hj (ih (by omega))
  have hh := hi _ le_rfl
  have hv := hh.valid
  rw [Safe.last rfl hh.stage] at hv
  exact hv

end
end WM.Protect
