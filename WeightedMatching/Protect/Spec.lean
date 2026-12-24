import WeightedMatching.Robust.TrimCode
import WeightedMatching.Robust.Theorem

/-! Concrete lists for the robust pricing procedure. The unit graph
interface assigns multiplicity by list occurrences, even when two
records including their original edge numbers are identical. -/
namespace WM.Protect
open Scale Robust Lift Expansion Machine Trie Tree
noncomputable section

abbrev UnitIn := ℕ × ℕ × List ℕ × Edges ℝ
abbrev UnitPrice := UnitIn → T ℝ
abbrev Arcs := List (Arc ℝ)
abbrev VS := List ℕ

def error (E : Edges ℝ) (t : ℝ) (p : Vec ℕ) :=
  (E.map fun e => rho t (wt e - (p (src e)-p (dst e)))).sum

def Inside (vs : VS) (E : Edges ℝ) := ∀ e ∈ E, src e ∈ vs ∧ dst e ∈ vs

def Local (P : UnitPrice) (n L A : ℕ) (vs : VS) (E : Edges ℝ) : Prop :=
  ∀ y t, 0 < t → error E t (price n (P (n,L,vs,E))) ≤ A * error E t y

structure UnitBound {P : UnitPrice} (p : Code ℝ P) (n L A C : ℕ) : Prop where
  spec : ∀ vs E, vs.Nodup → Fits n vs → Inside vs E →
    vs.length+E.length ≤ (2^L)^5 →
    Local P n L A vs E ∧ p.time (n,L,vs,E) ≤ C * (vs.length+E.length+1)

variable {ι : Type}

def record (G : Net ι ℕ) (key : ι → ℕ) (e : ι) : Edge ℝ :=
  (key e,G.D.tail e,G.D.head e,G.c e)
def encode (G : Net ι ℕ) (key : ι → ℕ) (e : ι) : Arc ℝ := (record G key e,G.w e)

structure Data [DecidableEq ι] (G : Net ι ℕ) (l : List ι) (vs : VS) (n L N k : ℕ) : Prop where
  small : k ≤ N
  cover : vs.length + l.length ≤ N
  different : vs.Nodup
  fields : Fits n vs
  bits : 12*L + 3 ≤ n
  logpos : 0 < L
  max : N ≤ (2^L)^2
  nodup : l.Nodup
  all : l.toFinset = G.E
  ends : Closed G vs.toFinset
  size : Size G (2^L) k

variable [DecidableEq ι] {G : Net ι ℕ} {l : List ι} {vs : VS} {n L N k : ℕ}

namespace Data
variable (h : Data G l vs n L N k)
include h

theorem budget : 0 < k := h.size.budget
theorem max₁ : (N:ℝ) ≤ ((2:ℝ)^L)^2 := by exact_mod_cast h.max

theorem bound : 2*N ≤ 2^n := by
  have ht := h.max
  rw [← pow_mul] at ht
  apply (Nat.mul_le_mul_left 2 ht).trans
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by have := h.bits; omega)

theorem field_len : vs.length ≤ 2^n := by have := h.bound; have := h.cover; omega
theorem edge_len : 2*l.length ≤ 2^n := by have := h.bound; have := h.cover; omega

theorem count : G.E.card ≤ N := by
  rw [← h.all,List.toFinset_card_of_nodup h.nodup]
  have := h.cover; omega

theorem edge_iff (e : ι) : e ∈ l ↔ e ∈ G.E := by rw [← h.all,List.mem_toFinset]

theorem inside (key : ι → ℕ) : Inside vs (l.map (record G key)) := by
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hv,hw⟩ := h.ends e ((h.edge_iff e).mp he)
  exact ⟨List.mem_toFinset.mp hv,List.mem_toFinset.mp hw⟩

theorem atMost : N + N * (N/k + 1) ≤ (2^L)^5 := by
  let M := 2^L
  have hm : 2 ≤ M := Nat.pow_le_pow_right (by decide : 0 < 2) h.logpos
  have hs : N ≤ M^2 := h.max
  have h₁ := Nat.div_le_self N k
  have h₂ : 2 ≤ M^2 := by nlinarith
  have h₃ : N + N*(N/k+1) ≤ M^2 + M^2*(M^2+1) :=
    Nat.add_le_add hs (Nat.mul_le_mul hs (Nat.add_le_add_right (h₁.trans hs) 1))
  apply h₃.trans
  calc
    M^2 + M^2 * (M^2+1) = M^2 * (M^2+2) := by ring
    _ ≤ M^2 * (M^2*M) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = M^5 := by ring

theorem drop {F : Finset ι} {x : Vec ℕ} {s : List ι}
    (hn : s.Nodup) (he : s.toFinset = G.E \ F) (hs : s.length ≤ l.length) :
    Data (rest G F x) s vs n L N k where
  small := h.small
  cover := (Nat.add_le_add_left hs _).trans h.cover
  different := h.different
  fields := h.fields
  bits := h.bits
  logpos := h.logpos
  max := h.max
  nodup := hn
  all := he
  ends := fun _ hb => h.ends _ (Finset.mem_sdiff.mp hb).1
  size := ⟨h.size.one,h.budget,h.size.spare,
    (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans h.size.card,
    fun _ hb => h.size.lower _ (Finset.mem_sdiff.mp hb).1,
    fun _ hb => h.size.upper _ (Finset.mem_sdiff.mp hb).1⟩

end Data

theorem unit_error (G : Net ι ℕ) (key : ι → ℕ) (l : List ι)
    (hl : l.Nodup) (he : l.toFinset = G.E) (x : Vec ℕ) (t : ℝ) :
    error (l.map (record G key)) t x = err (unit G) t x := by
  simp only [error,List.map_map,err,Robust.unit,Net.res,errors,one_mul,← he,List.sum_toFinset _ hl]
  rfl

end
end WM.Protect
