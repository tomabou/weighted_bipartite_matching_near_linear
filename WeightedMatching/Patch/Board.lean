import WeightedMatching.Patch.Amend
namespace WM.Route.Patch
open Cut Block Finset Refine Trie
noncomputable section

def label (n : ℕ) (t : Labels) (i : ℕ) (o : Option NewPoint) :=
  o.elim t fun u => put n t (u.2.1,i)
def output (n : ℕ) (t : Board) (i : ℕ) (o : Option NewPoint) (x : Packet) : Board :=
  (t.1,label n t.2.1 i o,put n t.2.2 (i,x))

/-- The caller supplies just the changed unit edges within the one
affected part. Other parts may have fewer external incidences. -/
structure Transition (a : Setup) (z : World) (s : Owners) (z' : World) (q : Owners)
    (i : ℕ) (r : Batch) : Prop where
  support : z'.X=z.X
  existsId : i ∈ names z.V s
  mapping : ∀ v ∈ z.X, (q ∘ z'.r) v = (s ∘ z.r) v
  read : ∀ t, LabelsOK a.n z.V s t → LabelsOK a.n z'.V q (label a.n t i r.1)
  plan : Plan a z (z.partOf s i) z' (z'.partOf q i) r
  less : ∀ v ∈ z.V, need a z' (z'.partOf q (s v)) v ≤ need a z (z.partOf s (s v)) v
  others : ∀ j, j ≠ i → z'.partOf q j=z.partOf s j ∧
    induced z'.J (z'.partOf q j) = induced z.J (z.partOf s j) ∧
    ∀ v ∈ z.partOf s j, z'.A v=z.A v

variable {a : Setup} {z z' : World} {s q : Owners} {t : Board} {i j : ℕ}
  {r : Batch} {x : Packet} {o : Option NewPoint} {m : Mass}

theorem Setup.lower (a : Setup) (hi : i < t.1) (f : Packet → ℕ) :
    f (a.get t i) ≤ a.total t f :=
  single_le_sum (f := fun j => f (a.get t j)) (by intros; omega) (mem_range.mpr hi)

namespace Transition
variable (tr : Transition a z s z' q i r)
include tr

theorem sites : names z'.V q=names z.V s := by
  unfold World.V
  rw [← outer_names,← outer_names,tr.support,same_names tr.mapping]
theorem id (h : Block.Valid a z s t []) : i < t.1 := mem_range.mp (h.names ▸ tr.existsId)
theorem other (hj : j ≠ i) (h : Record a z (z.partOf s j) x True) :
    Record a z' (z'.partOf q j) x True := by
  obtain ⟨he,hk,hm⟩ := tr.others j hj
  obtain ⟨m,hr,hx⟩ := h
  have hg : Protected a z' (z'.partOf q j) m := by
    rw [Protected.eq,hk]
    intro v hv
    rw [he] at hv
    obtain ⟨hv,he'⟩ := mem_fiber.mp hv
    have hu := tr.less v hv; rw [he'] at hu
    exact (Nat.add_le_add_right hu _).trans ((Protected.eq ..).mp hr.guard v (mem_fiber.mpr ⟨hv,he'⟩))
  have hc : Shard.Covers z'.J (z'.partOf q j) a.θ m :=
    fun v hv => (Nat.le_add_left _ _).trans (hg v hv)
  exact ⟨m,⟨⟨by rw [hk,he]; exact hr.shard.ok,by rw [he]; exact hr.shard.ne,
    by rw [he]; exact hr.shard.fit,hc⟩,by rw [he]; exact hr.amount.ext hm,hg⟩,by rw [hk,he]; exact hx⟩

variable (hz : Sized a z) (h : Block.Valid a z s t [])
include hz h
theorem correct (hx : Record a z' (z'.partOf q i) x False) :
    Block.Valid a z' q (output a.n t i r.1 x) [i] := by
  have hi := tr.id h
  refine ⟨tr.read _ h.labels,tr.sites.trans h.names,fun j hj => (List.mem_singleton.mp hj).symm ▸ hi,?_⟩
  intro j hj
  change Record _ _ _ (a.get (replace a.n t i x) j) _
  rw [get_replace (h.space hz) hi hj]
  by_cases he : j=i
  · subst j; simpa using hx
  rw [if_neg he]
  simpa [he] using tr.other he (by simpa using h.rows _ hj)

theorem applied (hs : 2*(a.volume t+increase r)<2^a.b) :
    let y := amend a.n (a.get t i) r
    let b := output a.n t i r.1 y
    Block.Valid a z' q b [i] ∧ a.volume b=a.volume t+increase r ∧
    a.potential b ≤ a.potential t+2*a.b*increase r ∧
    P.amend.time (a.n,a.get t i,r)+a.bank b ≤ a.bank t+tariff a*work r := by
  have hi := tr.id h
  let x := a.get t i
  obtain ⟨m,hx,_⟩ := h.rows i hi
  have hh : Shard.active x.1 ≤ a.volume t := Setup.lower a hi (fun x => Shard.active x.1)
  obtain ⟨hy,he,hp,ht⟩ := amortized hx tr.plan (by change 2*(Shard.active x.1+increase r)<_; omega)
  let y := amend a.n x r
  have hv (f : Packet → ℕ) : a.total (output a.n t i r.1 y) f + f x = a.total t f + f y :=
    replace_total (h.space hz) hi y f
  refine ⟨tr.correct hz h hy,?_,?_,?_⟩
  · have := hv (fun x => Shard.active x.1)
    simp only [x,y,Setup.volume] at this ⊢; omega
  · have := hv (fun x => 2*Shard.integral x.1)
    simp only [x,y,Setup.potential] at this ⊢; omega
  · have := hv a.value
    simp only [x,y,Setup.bank] at this ⊢; omega
end Transition

end
end WM.Route.Patch
