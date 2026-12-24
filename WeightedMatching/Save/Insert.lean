import WeightedMatching.Save.Pair
namespace WM.Save
open Route.Refine Route.Cut Finset
open Route (Verts)
open Layer (Base SetE)
noncomputable section

def HeldBy (c : Cache) (r : Owners) (v j : ℕ) :=
  (j=r v ∨ v ∈ (c j).1) ∧ ∀ u, v ∈ (c u).1 → u=j
def add (B : Base) (H : SetE) (Z : Verts) (r : Owners) (v j : ℕ) :=
  if r v ∈ names Z r then [] else renew B H (insert v Z) r (r v) j

variable {B : Base} {H : SetE} {X Z Y S : Verts} {k n N i j v p : ℕ} {r q : Owners}
  {a : Slot} {c : Cache}

theorem Fits.add (h : Fits B k H Z r i a) (hv : v ∈ B.X)
    (hi : lit Z r i ↔ lit (insert v Z) r i) (he : v ∉ a.1) :
    Fits B k H (insert v Z) r i a := by
  refine ⟨h.sub,h.full,?_,fun hl => h.none (mt hi.mp hl),h.bound,fun hl => h.lower (hi.mpr hl)⟩
  intro u hu hh
  obtain hh|hh := lit.add.mp hh
  · exact he (h.full _ hu (mem_fiber.mpr ⟨hv,hh.symm⟩))
  · exact h.free _ hu hh

theorem Valid.insert_active (h : Valid B k H Z r c) (hv : v ∈ B.X) (hl : lit Z r (r v)) :
    Valid B k H (insert v Z) r c := by
  refine ⟨⟨fun u => (h.rows u).add hv ?_ (fun hx => (h.rows _).free _ hx hl),h.sep⟩,h.tight⟩
  rw [lit.add]; exact ⟨Or.inr,fun hx => hx.elim (fun he => he.symm ▸ hl) id⟩

theorem add_ok (b : Ruler.Limits B n k N) (hs : H ⊆ B.E)
    (h : Valid B k H Z r c) (hf : Route.Tally.Fit n (names B.X r)) (hz : Z ⊆ B.X)
    (hv : v ∈ B.X) (hj : HeldBy c r v j) :
    Advice B k n H Z (insert v Z) r r c ∅ 1 (add B H Z r v j) := by
  rw [add]; split
  · next hl =>
    apply skip (h.insert_active hv hl)
    intro u; rw [lit.add]
    exact ⟨Or.inr,fun hx => hx.elim (fun he => he.symm ▸ (show lit Z r (r v) from hl)) id⟩
  · have he : j ∈ names B.X r := hj.1.elim
      (fun he => he.symm ▸ name r hv) (fun hm => ((h.rows j).host hm).name hz)
    apply two b hs h.sep (hf _ (name r hv)) (hf _ he) (by decide)
    have ho (i : ℕ) (hi : i≠r v) : lit Z r i ↔ lit (insert v Z) r i := by simp [lit.add,hi]
    exact ⟨fun u hu hm => (h.rows u).add hv (ho u hu) (fun h' => hm (hj.2 _ h')),
      fun u _ _ => h.tight u,fun u hu _ => ho u hu⟩

end
end WM.Save
