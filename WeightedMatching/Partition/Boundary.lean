import WeightedMatching.Save.Decide

/-! Maintaining exact boundary capacities by visiting just the surviving
incidences of the original atoms that changed owners. -/
namespace WM.Partition
open Route.Refine Route.Cut Finset Machine Machine.Code
open Route (Verts)
open Layer (Base SetE Arc L R)
open Save (cut)
noncomputable section

def one (r : Owners) (i v : ℕ) : ℝ := if decide (r v=i) then 1 else 0
def tax (r : Owners) (i : ℕ) (e : Arc) := e.2*|one r i (L e)-one r i (R e)|
def delta (r q : Owners) (i : ℕ) (l : List Arc) :=
  (l.map fun e => tax q i e-tax r i e).sum

variable {B : Base} {H : SetE} {r q : Owners} {b : Notice} {e : Arc}
  {i j n v : ℕ} {l : List Arc}

theorem cut_eq (hs : H ⊆ B.E) (r : Owners) (i : ℕ) :
    cut B H r i=∑ e ∈ H, tax r i e := by
  refine sum_congr rfl fun e he => ?_
  obtain ⟨hl,hr⟩ := B.ends _ (hs he)
  simp [tax,one,Scale.indicator,hl,hr]
theorem cut_erase (hs : H ⊆ B.E) (he : e ∈ H) (r : Owners) (i : ℕ) :
    cut B (H.erase e) r i=cut B H r i-tax r i e := by
  rw [cut_eq ((erase_subset ..).trans hs),cut_eq hs,← sum_erase_add _ _ he,add_sub_cancel_right]
theorem cut_delta (hs : H ⊆ B.E) (hc : Change B.X n r b q)
    (hu : l.Nodup) (hl : l.toFinset=Layer.touch H (moved b)) (i : ℕ) :
    cut B H q i=cut B H r i+delta r q i l := by
  rw [delta,← List.sum_toFinset _ hu,hl,cut_eq hs,cut_eq hs]
  have ht : ∑ e ∈ Layer.touch H (moved b), (tax q i e-tax r i e)=
      ∑ e ∈ H, (tax q i e-tax r i e) := by
    refine sum_subset (Layer.touch_sub ..) fun e he hm => ?_
    obtain ⟨hl,hr⟩ := B.ends _ (hs he)
    have hh := not_or.mp (fun hx => hm (Layer.mem_touch.mpr ⟨he,hx⟩))
    simp [tax,one,hc.keep hl hh.1,hc.keep hr hh.2]
  rw [ht,sum_sub_distrib]; ring

theorem cut_out (hi : i ∉ names B.X r) : cut B H r i=0 := by
  have hs' : fiber B.X r i=∅ := eq_empty_of_forall_notMem fun _ hv =>
    hi (mem_names.mpr ⟨_,mem_fiber.mp hv⟩)
  simp [Save.cut,hs',Tower.boundary,Scale.indicator]
theorem cut_constant (hs : H ⊆ B.E) (j i : ℕ) : cut B H (Route.Patch.only j) i=0 := by
  rw [cut_eq hs]
  simp [tax,one,Route.Patch.only]

abbrev At := ℕ × Labels × ℕ
abbrev Shift := ℕ × Labels × Labels × ℕ
def view (a : At) (e : Arc) := tax (Route.Refine.read a.1 a.2.1) a.2.2 e
def change (a : Shift) (l : List Arc) :=
  delta (Route.Refine.read a.1 a.2.1) (Route.Refine.read a.1 a.2.2.1) a.2.2.2 l
theorem tax_same (hs : e ∈ B.E) {x : Labels} (hx : LabelsOK n B.X r x) (i : ℕ) :
    view (n,x,i) e=tax r i e := by
  obtain ⟨hl,hr⟩ := B.ends _ hs
  simp [view,tax,one,hx _ hl,hx _ hr]
theorem delta_same (hs : H ⊆ B.E) (hc : Change B.X n r b q)
    (hu : l.Nodup) (hl : l.toFinset=Layer.touch H (moved b)) {x y : Labels}
    (hx : LabelsOK n B.X r x) (hy : LabelsOK n B.X q y) (i : ℕ) :
    cut B H q i=cut B H r i+change (n,x,y,i) l := by
  rw [cut_delta hs hc hu hl]
  unfold change delta; congr 2
  apply List.map_congr_left
  intro e he
  have ha := hs (Layer.touch_sub H (moved b) (hl ▸ List.mem_toFinset.mpr he))
  exact congrArg₂ (· - ·) (tax_same ha hy i).symm (tax_same ha hx i).symm
end
end WM.Partition
