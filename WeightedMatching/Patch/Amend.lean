import WeightedMatching.Patch.Prepare
namespace WM.Route.Patch
open Cut Block Finset Machine Machine.Code
noncomputable section

variable {a : Setup} {z z' : World} {V U : Verts} {x : Packet}
  {m : Mass} {o : Option NewPoint} {r : Batch} {t : Board} {i : ℕ}

theorem Extension.sub (h : Extension a z V z' U o) : V ⊆ U := by
  cases h with
  | same he _ => rw [he]
  | more _ _ _ he _ _ _ _ => rw [he]; exact subset_insert _ _

theorem present (h : Ready a z V m x) (hp : Plan a z V z' U r) :
    let y := amend a.n x r
    (∃ m', Presented a z' U (induced z'.J U) m' y ∧ volume m' U = volume m V+increase r) ∧
    P.amend.time (a.n,x,r)+cash a y.1 ≤ cash a x.1+4*due a*work r := by
  let E := induced z.J V
  let F := E \ r.2.1.toFinset
  let u := prepare a.n x r.1
  obtain ⟨⟨m',hu,he⟩,ht⟩ := prepare_spec h hp.expansion hp.old
  obtain ⟨hm,hb⟩ := Panel.withdraw_spec a.ok.toRules hu.ok hp.drop hp.was
  have hf := hp.fit
  rw [← hp.now] at hf
  have hc : Closed U r.2.2.toFinset := by
    intro e he
    apply induced_closed z'.J U
    rw [← hp.now]; exact mem_union_right _ he
  obtain ⟨hy,hk⟩ := link a hm hp.add hp.disjoint hf hc
  rw [hp.now] at hy
  refine ⟨⟨_,⟨hy,hu.amount,?_⟩,?_⟩,?_⟩
  · intro v hv
    have := hu.need v hv
    have hd := degree_mono (sdiff_subset : F ⊆ E) v
    rw [← hp.now,split_degree hp.disjoint,charged]
    unfold F E at hd; omega
  · rw [volume_charged hc,he,List.toFinset_card_of_nodup hp.add,increase,add_assoc]
  · have htime := P.amend_time a.n x r
    have := large a
    unfold amend
    simp only [provision,cash,due] at ht hk hb ⊢
    dsimp only at htime
    unfold work increase; unfold due at this; ring_nf at *; omega

def tariff (a : Setup) := 4*due a + 2*(Shard.factor a.p a.g a.d a.θ+a.overhead)*a.b

theorem amortized (h : Ready a z V m x) (hp : Plan a z V z' U r)
    (hh : 2*(Shard.active x.1+increase r) < 2^a.b) :
    let y := amend a.n x r
    Record a z' U y False ∧
    Shard.active y.1 = Shard.active x.1+increase r ∧
    2*Shard.integral y.1 ≤ 2*Shard.integral x.1+2*a.b*increase r ∧
    P.amend.time (a.n,x,r)+a.value y ≤ a.value x+tariff a*work r := by
  obtain ⟨⟨m',hy,he⟩,ht⟩ := present h hp
  have hs : Shard.active (amend a.n x r).1 = Shard.active x.1+increase r := by
    rw [Shard.active,Shard.active,hy.ok.size,h.shard.ok.size,he]
  have him : Protected a z' U m' := (Protected.eq ..).mpr hy.need
  have hc : Shard.Covers z'.J U a.θ m' := fun v hv => (Nat.le_add_left _ _).trans (him v hv)
  have hi : Shard.integral (amend a.n x r).1 ≤ Shard.integral x.1+a.b*increase r := by
    change Panel.reserveCost (Shard.active (amend a.n x r).1) ≤ _
    rw [hs]
    exact Panel.reserve_grow _ _ _ (by omega)
  refine ⟨⟨m',⟨⟨hy.ok,h.shard.ne.mono hp.expansion.sub,?_,hc⟩,hy.amount,him⟩,False.elim⟩,
    hs,by rw [mul_assoc]; omega,?_⟩
  · rw [he,← h.shard.ok.size]; exact hh
  · have hh' : increase r ≤ work r := by unfold work; omega
    have := Nat.mul_le_mul_left ((Shard.factor a.p a.g a.d a.θ+a.overhead)*2) (hi.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left a.b hh') _))
    unfold cash at ht
    simp only [Setup.value,Shard.amount,tariff]
    ring_nf at *; omega

end
end WM.Route.Patch
