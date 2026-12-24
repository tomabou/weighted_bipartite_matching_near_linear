import WeightedMatching.Ruler.Tree

/-! The active node inherits the ordinary name. A mark can change
its name only on the side containing at most half the original atoms. -/
namespace WM.Save
open Route.Refine Route.Cut Finset
open Route (Verts)
noncomputable section

def lit (Z : Verts) (r : Owners) (i : ℕ) := i ∈ names Z r
def carried (Z : Verts) (b : Notice) := moved b ∩ Z
def risk (X Z : Verts) (r : Owners) := reserve X r (flag Z)
def Marked (Z : Verts) (l : List ℕ) (m : List ℕ) :=
  m.Nodup ∧ m.toFinset=l.toFinset ∩ Z
def countAt (Z : Verts) (r : Owners) (i : ℕ) := (fiber Z r i).card

variable {X Z Y : Verts} {n v i j : ℕ} {r q : Owners} {b : Notice}

theorem lit_iff : lit Z r i ↔ ∃ v ∈ Z, r v=i := mem_names
theorem lit_pos : lit Z r i ↔ 0<countAt Z r i :=
  ⟨fun h => count_pos h,fun h => by
    obtain ⟨_,hv⟩ := card_pos.mp h; exact mem_names.mpr ⟨_,mem_fiber.mp hv⟩⟩
theorem lit.name (h : lit Z r i) (hz : Z ⊆ X) : i ∈ names X r :=
  image_subset_image hz h
theorem lit.mark (hv : v ∈ Z) (r : Owners) : lit Z r (r v) := Route.Refine.name _ hv
theorem lit.add : lit (insert v Z) r i ↔ i=r v ∨ lit Z r i := by simp [lit,names]
theorem countAt_eq (hz : Z ⊆ X) (r : Owners) (i : ℕ) :
    countAt Z r i=(fiber X r i ∩ Z).card := by
  unfold countAt; congr 1; ext v; simp only [mem_fiber,mem_inter]; exact
    ⟨fun h => ⟨⟨hz h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
theorem countAt_insert (hv : v ∉ Z) (r : Owners) (i : ℕ) :
    countAt (insert v Z) r i=countAt Z r i+if r v=i then 1 else 0 := by
  simp only [countAt,fiber,filter_insert]; split
  · rw [card_insert_of_notMem (by simp [hv])]
  · rw [add_zero]

namespace Split
variable (h : Change X n r b q) (hz : Z ⊆ X)
include h hz
theorem new : ¬lit Z r b.2.1 := fun hl => h.new (hl.name hz)
theorem other (hi : i ≠ b.1) (hj : i ≠ b.2.1) : countAt Z q i=countAt Z r i := by
  rw [countAt_eq hz,countAt_eq hz,h.other hi hj]
theorem same (hi : i ≠ b.1) (hj : i ≠ b.2.1) : lit Z q i ↔ lit Z r i := by
  rw [lit_pos,lit_pos,other h hz hi hj]
theorem fresh : countAt Z q b.2.1=(carried Z b).card := by rw [countAt_eq hz,h.fresh]; rfl
theorem kept : countAt Z q b.1+(carried Z b).card=countAt Z r b.1 := by
  rw [countAt_eq hz,countAt_eq hz,h.remain,carried]
  rw [show (fiber X r b.1 \ moved b) ∩ Z=(fiber X r b.1 ∩ Z) \ (moved b ∩ Z) by
    ext; simp; tauto]
  exact card_sdiff_add_card_eq_card (inter_subset_inter h.sub Subset.rfl)
theorem no_move (hc : ¬(carried Z b).Nonempty) : ∀ v ∈ Z, q v = r v :=
  fun v hv => h.keep (hz hv) (fun hm => hc ⟨v,mem_inter.mpr ⟨hm,hv⟩⟩)
omit hz in
theorem spend : risk X Z q+(carried Z b).card ≤ risk X Z r := by
  have hs := h.spend (flag Z)
  have hm : volume (flag Z) (moved b)=(carried Z b).card := by
    simp [volume,flag,carried]
  rw [hm] at hs; exact hs
end Split

theorem risk_eq (hz : Z ⊆ X) (r : Owners) : risk X Z r=∑ v ∈ Z, depth X r v := by
  simp [risk,reserve,flag,ite_mul,inter_eq_right.mpr hz]
theorem risk_insert (hz : Z ⊆ X) (hv : v ∈ X) (hx : X.card ≤ 2^n) (r : Owners) :
    risk X (insert v Z) r ≤ risk X Z r+n := by
  by_cases he : v ∈ Z
  · rw [insert_eq_of_mem he]; omega
  rw [risk_eq (insert_subset hv hz),risk_eq hz,sum_insert he,add_comm]
  exact Nat.add_le_add_left (depth_le hx r v) _
end
end WM.Save
