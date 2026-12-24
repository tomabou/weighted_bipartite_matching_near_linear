import WeightedMatching.Save.Edits
namespace WM.Save
open Route.Refine Route.Cut Finset
open Route (Verts)
open Layer (Base SetE Arc)
noncomputable section

def refresh (i : ℕ) (a t : ℝ) : Edits :=
  if decide (2*a < t) then [reset i a] else []

def check (B : Base) (H : SetE) (r : Owners) (c : Cache) (i : ℕ) :=
  refresh i (cut B H r i) (c i).2

structure Repaired (B : Base) (k n : ℕ) (H : SetE) (Z : Verts) (r : Owners)
    (c : Cache) (i : ℕ) (l : Edits) : Prop where
  legal : Legal B.X n c l
  shape : Shape B k H Z r (applyEdits c l)
  tight : Tight B H r i (applyEdits c l i)
  only : ∀ j ∈ ids l, j=i
  length : l.length ≤ 1
  free : ∀ m, work m l=0
  spend : stamp k n (applyEdits c l) + (dirty l).length ≤ stamp k n c

variable {B : Base} {H F : SetE} {Z : Verts} {k n N i j v : ℕ} {r : Owners} {e : Arc}
  {a : Slot} {c : Cache} {l : Edits}

theorem repair (b : Ruler.Limits B n k N) (hs : H ⊆ B.E)
    (h : Shape B k H Z r c) (hi : i < 2^n) :
    Repaired B k n H Z r c i (check B H r c i) := by
  rw [check,refresh]; simp only [decide_eq_true_eq]; split
  · next ht =>
    have hl : lit Z r i := by
      by_contra hh; rw [(h.rows i).none hh] at ht
      change 2*cut B H r i < 0 at ht; linarith [cut_nonneg hs r i]
    obtain ⟨hu,ht'⟩ := clean_ok b hs Z r i
    have he : clean B H Z r i=(∅,cut B H r i) := by
      simp [clean,show i ∈ names Z r from hl]
    rw [he] at hu ht'
    refine ⟨legal_reset hi _ _,?_,?_,by simp [ids,reset],by simp,by simp [work,reset],?_⟩
    · rw [apply_cons,apply_nil,reset_eq]; exact shape_update h i hu (by simp)
    · simpa only [apply_cons,apply_nil,reset_eq,Function.update_self] using ht'
    · rw [apply_cons,apply_nil,reset_eq,dirty_reset,List.length_singleton]
      have hd := drop (h.rows i).bound (cut_nonneg hs r i) ht
      have hh := stamp_set k hi c (∅,cut B H r i); dsimp only at hh; omega
  · next ht =>
    exact ⟨.nil _,h,le_of_not_gt ht,by simp [ids],by simp,by simp [work],by simp [dirty]⟩

theorem Repaired.same (h : Repaired B k n H Z r c i l) (hj : j≠i) :
    applyEdits c l j=c j := unchanged _ (fun hh => hj (h.only _ hh))

theorem Repaired.finish (h : Repaired B k n H Z r c i l)
    (hh : ∀ j, j ≠ i → Tight B H r j (c j)) :
    Valid B k H Z r (applyEdits c l) := by
  refine ⟨h.shape,fun j => ?_⟩
  by_cases he : j=i
  · subst j; exact h.tight
  rw [h.same he]; exact hh _ he

theorem erase_cut (hs : H ⊆ B.E) (he : e ∈ H) (r : Owners)
    (hi : i ≠ r (Layer.L e)) (hj : i ≠ r (Layer.R e)) :
    cut B (H.erase e) r i=cut B H r i := by
  rw [cut,cut,boundary_eq,boundary_eq,filter_erase,
    erase_eq_of_notMem (by
      obtain ⟨hl,hr⟩ := B.ends _ (hs he)
      simp [crossing,hi.symm,hj.symm,hl,hr])]
end
end WM.Save
