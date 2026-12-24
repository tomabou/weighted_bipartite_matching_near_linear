import WeightedMatching.Track.Split
namespace WM.Track
open Route.Refine Route.Cut Finset
open Route (Verts)
open Layer (Base SetE)
open Save (lit Gains Shelf Cache)
noncomputable section

variable {B : Base} {n k : ℕ} {a d : Scene} {p q : Place} {x : State} {r : Owners}
  {l : Log} {c : Cache} {X : Verts}
theorem reserve_same (m : Mass) (he : ∀ v ∈ X, r v=q.r v) : reserve X r m=reserve X q.r m := by
  refine sum_congr rfl fun v hv => ?_
  simp only [depth,count,he v hv,same_fiber he]

namespace Valid
variable (h : Valid B k n a q x) (he : ∀ v ∈ B.X, r v=q.r v)
include h he
theorem agree : Valid B k n a ⟨r,q.c⟩ x := by
  have hz : ∀ v ∈ a.Z, r v=q.r v := fun v hv => he v (h.marks hv)
  have ht (i : ℕ) : lit a.Z r i ↔ lit a.Z q.r i := by rw [lit,lit,same_names hz]
  refine ⟨⟨fun v hv => (h.rows.labels v hv).trans (he v hv).symm,?_,?_,?_⟩,
    ⟨⟨?_,h.cache.sep⟩,?_⟩,h.shelf,h.sub,h.marks⟩
  · intro i hi
    rw [show (Place.mk r q.c).r=r from rfl,same_names he] at hi
    rw [show (Place.mk r q.c).r=r from rfl,same_fiber he]; exact h.rows.index _ hi
  · simpa only [same_names he] using (show Route.Tally.Fit n (names B.X q.r) from h.rows.fit)
  · intro i hi; simp only [h.rows.rows i hi,Partition.data,Save.countAt,Save.cut,same_fiber he,same_fiber hz]
  · intro i; have hu := h.cache.rows i
    refine ⟨hu.sub,?_,?_,fun hn => hu.none (mt (ht i).mpr hn),hu.bound,?_⟩
    · intro v hv; simp only [he _ (hu.sub hv),same_fiber he]; exact hu.full v hv
    · intro v hv; simp only [he _ (hu.sub hv),ht]; exact hu.free v hv
    · intro hi; simp only [Save.memory,same_fiber he]; exact hu.lower ((ht _).mp hi)
  · intro i; simp only [Save.Tight,Save.cut,same_fiber he]; exact h.cache.tight i
theorem same (j : Frame B n d p a q l) : Frame B n d p a ⟨r,q.c⟩ l := by
  have hz : ∀ v ∈ a.Z, r v=q.r v := fun v hv => he v (h.marks hv)
  refine ⟨j.toFits,j.more,?_,?_,?_,?_⟩
  · intro v hv hn
    obtain ⟨ho,hl⟩ := j.owner v hv hn
    refine ⟨(he _ hv).trans ho,Eq.trans ?_ hl⟩
    simp only [Track.location,he v hv]
  · intro i hi; rw [← j.data _ hi]
    simp only [packet,Partition.data,Save.countAt,Save.cut,same_fiber he,same_fiber hz]
  · intro i hi; obtain ⟨ha,hb,hc⟩ := j.sparse i hi
    exact ⟨by simpa only [lit,same_names hz] using ha,hb,fun v hv hh =>
      (hz v (j.more hv)).trans (hc v hv hh)⟩
  · intro v hv hn; exact (hz v (j.more hv)).trans (j.moved v hv hn)
end Valid
end
end WM.Track
