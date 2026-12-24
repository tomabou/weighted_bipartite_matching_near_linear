import WeightedMatching.Save.Split
namespace WM.Save
open Route.Refine Route.Cut Finset
open Route (Verts)
open Layer (Base SetE)
noncomputable section

def split (B : Base) (H : SetE) (Z : Verts) (r q : Owners) (c : Cache) (b : Notice) :=
  if b.2.1 ∈ names Z q then renew B H Z q b.1 b.2.1
  else if b.1 ∈ names Z r then peel b::check B H q c b.1 else []

variable {B : Base} {H : SetE} {Z : Verts} {k n N i : ℕ}
  {r q : Owners} {b : Notice} {c : Cache}
theorem inactive (hs : H ⊆ B.E) (h : Valid B k H Z r c) (hz : Z ⊆ B.X)
    (hc : Change B.X n r b q) (hu : ¬ (carried Z b).Nonempty) (hl : ¬lit Z r b.1) :
    Valid B k H Z q c := by
  have he : names Z q=names Z r := same_names (Split.no_move hc hz hu)
  have hh {i} (hi : lit Z r i) : fiber B.X q i=fiber B.X r i :=
    hc.other (fun h => hl (h ▸ hi)) (fun h => Split.new hc hz (h ▸ hi))
  refine ⟨⟨fun i => (h.rows i).split hz hc (by rw [lit,lit,he]) hh,h.sep⟩,fun i => ?_⟩
  by_cases hi : lit Z r i
  · rw [Tight,cut,hh hi]; exact h.tight _
  · rw [Tight,(h.rows i).none hi]
    exact mul_nonneg (by norm_num) (cut_nonneg hs _ _)

theorem split_ok (hw : Ruler.Limits B n k N) (hs : H ⊆ B.E)
    (h : Valid B k H Z r c) (hf : Route.Tally.Fit n (names B.X r)) (hz : Z ⊆ B.X)
    (hc : Change B.X n r b q) :
    Advice B k n H Z Z r q c (moved b) (carried Z b).card (split B H Z r q c b) := by
  have hi := hf _ hc.old
  have hq : b.2.1 ∈ names Z q ↔ (carried Z b).Nonempty := by
    change lit Z q b.2.1 ↔ _; rw [lit_pos,Split.fresh hc hz,card_pos]
  rw [split,if_congr hq rfl rfl]
  split
  · next hp => exact two hw hs h.sep hi hc.fit (card_pos.mpr hp) (split_outside h hz hc)
  · next hp =>
    have he : names Z q=names Z r := same_names (Split.no_move hc hz hp)
    have hh (j : ℕ) : lit Z r j ↔ lit Z q j := by rw [lit,lit,he]
    split
    · next hl =>
      let d := change c (peel b)
      have ha := peeled h hz hc hl hp
      have hd : (d b.1).2 = (c b.1).2 := by simp [d]
      have hu : Repaired B k n H Z q d b.1 (check B H q c b.1) := by
        rw [check,← hd]; exact repair hw hs ha hi
      have hj : stamp k n d=stamp k n c := by
        have := stamp_set k hi c ((c b.1).1 ∪ moved b,(c b.1).2); dsimp only at this
        exact Nat.add_right_cancel this
      refine ⟨.cons ⟨hi,hc.distinct,hc.subX,peelable h.toShape hc hl⟩ hu.legal,
        hu.finish ?_,?_,?_,?_,fun i _ => hh i⟩
      · intro i hi
        have : d i=c i := Function.update_of_ne hi _ _
        rw [this]
        by_cases ht : i=b.2.1
        · subst i; rw [Tight,(h.rows _).none (Split.new hc hz)]
          exact mul_nonneg (by norm_num) (cut_nonneg hs _ _)
        exact (split_outside h hz hc).tight _ hi ht
      · rw [List.length_cons]; have := hu.length; omega
      · intro m
        change volume m (moved b)+work m (check B H q c b.1) ≤ _
        rw [hu.free,add_zero]
      · have := hu.spend; rw [hj] at this
        exact this.trans (Nat.le_add_right _ _)
    · next hl => exact skip (inactive hs h hz hc hp hl) hh
end
end WM.Save
