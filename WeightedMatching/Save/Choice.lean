import WeightedMatching.Save.Charge
namespace WM.Save
open Route.Refine Route.Cut Finset Machine Machine.Code
open Route (Verts)
open Layer (Base SetE)
noncomputable section
def markAt (i j u : ℕ) (a b : ℝ) : Edits :=
  if decide (u=0) then [reset i a,reset j b] else []
def divideAt (e : Notice) (u v : ℕ) (a b t : ℝ) : Edits :=
  if decide (v=0) then
    if decide (u=0) then [] else peel e::refresh e.1 a t
  else [reset e.1 (if decide (u=0) then 0 else a),reset e.2.1 b]
abbrev MarkIn := ℕ × ℕ × ℕ × ℝ × ℝ
abbrev DivideIn := Notice × ℕ × ℕ × ℝ × ℝ × ℝ
abbrev RemoveIn := ℕ × ℕ × ℝ × ℝ × ℝ × ℝ

variable {B : Base} {H : SetE} {Z : Verts} {k n N i j v : ℕ} {r q : Owners} {b : Notice}
  {c : Cache}
theorem lit_zero : countAt Z r i=0 ↔ i ∉ names Z r := by
  change _ ↔ ¬lit Z r i; rw [lit_pos]; omega

theorem mark_eq (h : Valid B k H Z r c) (hh : HeldBy c r v j) :
    markAt (r v) j (countAt Z r (r v)) (cut B H r (r v)) (cut B H r j) =
      add B H Z r v j := by
  have ha : j ∈ names (insert v Z) r := lit.add.mpr (hh.1.imp_right (fun hx => (h.rows _).host hx))
  have hb : r v ∈ names (insert v Z) r := name _ (mem_insert_self ..)
  by_cases hl : r v ∈ names Z r <;>
    simp only [markAt,add,lit_zero,hl,decide_eq_true_eq,if_true,if_false,not_true_eq_false,
      not_false_eq_true,renew,clean,ha,hb]

theorem divide_eq (hz : Z ⊆ B.X) (hc : Change B.X n r b q) (H : SetE) (c : Cache) :
    divideAt b (countAt Z q b.1) (countAt Z q b.2.1)
      (cut B H q b.1) (cut B H q b.2.1) (c b.1).2 = split B H Z r q c b := by
  simp only [divideAt,decide_eq_true_eq,lit_zero,split,renew,clean,check]
  by_cases hj : b.2.1 ∈ names Z q
  · by_cases hi : b.1 ∈ names Z q <;> simp [hj,hi]
  have hm : ¬(carried Z b).Nonempty := by
    rw [← card_pos,← Split.fresh hc hz,← lit_pos]; exact hj
  rw [if_pos hj,if_neg hj,same_names (Split.no_move hc hz hm)]
  by_cases hi : b.1 ∈ names Z r <;> simp [hi]
end
end WM.Save
