import WeightedMatching.Patch.Frame

namespace WM.Route.Patch
open Cut Block Finset Machine Machine.Code
noncomputable section

def provision (a : Setup) := 3*due a
structure Presented (a : Setup) (z' : World) (U : Verts) (E : Edges) (m : Mass) (y : Packet) : Prop where
  ok : Panel.Valid a.p a.d U E m y.1
  amount : Tally.Rep a.n y.2 U z'.A
  need : ∀ v ∈ U, Patch.need a z' U v+degree E v ≤ m v

variable {a : Setup} {z z' : World} {V U : Verts} {u : NewPoint} {x : Packet}
  {m : Mass} {o : Option NewPoint} {r : Batch}

theorem large (a : Setup) : 12000*(a.n+1)+100 ≤ due a := by
  unfold due Panel.changeFee Panel.edit Setup.n; ring_nf; omega
theorem provision_bound (a : Setup) (k : ℕ) :
    Panel.edit a.p a.d + 3000*(a.n+1)*(a.d+1)+56*k+920*(a.n+1)+
    Panel.extra a.p a.g a.d*(1+k)+100 ≤ provision a*(1+k+1) := by
  unfold provision due Panel.changeFee Panel.edit Setup.n; ring_nf; omega

theorem prepare_spec (h : Ready a z V m x) (he : Extension a z V z' U o)
    (hold : ∀ v ∈ V, need a z' U v ≤ need a z V v) :
    let y := prepare a.n x o
    (∃ m', Presented a z' U (induced z.J V) m' y ∧ volume m' U = volume m V + credit o) ∧
      P.prepare.time (a.n,x,o)+cash a y.1 ≤ cash a x.1+provision a*(credit o+1) := by
  have hv (v : ℕ) (hl : v ∈ V) := (Nat.add_le_add_right (hold v hl) _).trans
    ((Protected.eq ..).mp h.guard _ hl)
  cases he with
  | same hu hm =>
    subst U
    refine ⟨⟨_,⟨h.shard.ok,h.amount.ext hm,hv⟩,by simp [credit]⟩,?_⟩
    have := large a
    simp only [P.prepare,prepare,time_caseOpt,Option.elim_none,credit,provision]
    scalar_time; omega
  | @more u old fresh fit he hm hn ha bonus =>
    subst U
    obtain ⟨h₁,b₁⟩ := h.shard.ok.spawn a.ok.toRules fit fresh
    obtain ⟨h₂,b₂⟩ := h₁.grow a.ok.toRules (mem_insert_self u.2.1 V) u.2.2.2
    refine ⟨⟨_,⟨h₂,tally_ok h.amount old fit hm hn ha,?_⟩,more_volume _ fresh _⟩,?_⟩
    · intro i hi
      by_cases hh : i=u.2.1
      · subst i
        rw [Shard.degree_zero (induced_closed z.J V) fresh,add_zero]
        simpa [Panel.increase,Panel.addOne] using bonus
      · simpa [Panel.increase,Panel.addOne,hh] using hv i ((mem_insert.mp hi).resolve_left hh)
    · have := Panel.P.spawn_time h.shard.ok u.2.1
      have hg : Panel.P.grow.time (Panel.spawn x.1 u.2.1,u.2.1,u.2.2.2) ≤
          3000*(a.n+1)*(a.d+1)+56*u.2.2.2 := Panel.P.grow_time h₁ _ _
      have := P.tally_time a.n x.2 u
      have hh := provision_bound a u.2.2.2
      rw [mul_add (Panel.extra ..),mul_one] at hh
      simp only [P.prepare,P.create,prepare,time_caseOpt,Option.elim_some,credit,cash,create]
      scalar_time; omega

def amend (n : ℕ) (x : Packet) (r : Batch) : Packet :=
  let y := prepare n x r.1
  (Shard.load (Panel.withdraw y.1 r.2.1) r.2.2,y.2)
namespace P
abbrev Request := ℕ × Packet × Batch
def applyEdits : Code ℝ (fun a : Request × Packet =>
    (Shard.load (Panel.withdraw a.2.1 a.1.2.2.2.1) a.1.2.2.2.2,a.2.2)) :=
  ((((arg.snd.fst.pair arg.fst.snd.snd.snd.fst).seq Panel.P.withdraw).pair
    arg.fst.snd.snd.snd.snd).seq Shard.P.load).pair arg.snd.snd
def amend : Code ℝ (fun u : Request => Patch.amend u.1 u.2.1 u.2.2) :=
  ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq prepare).extend applyEdits
theorem amend_time (n : ℕ) (x : Packet) (r : Batch) :
    let y := Patch.prepare n x r.1
    amend.time (n,x,r) ≤ prepare.time (n,x,r.1)+Panel.P.withdraw.time (y.1,r.2.1)+
      Shard.P.load.time (Panel.withdraw y.1 r.2.1,r.2.2)+85 := by
  unfold amend applyEdits; scalar_time; omega
end P

end
end WM.Route.Patch
