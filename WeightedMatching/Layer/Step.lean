import WeightedMatching.Layer.Time

/-! Synchronous semantics of one real edge deletion or one point split.
Only edit batches are materialized. Ever-activated counts are ghost data. -/
namespace WM.Layer
open Route.Refine Route.Cut Finset Machine Machine.Code
noncomputable section
def Model.cost (G : Model) := Route.Patch.cost G.a + 14000*(G.a.n+G.k+1)
def Result (G : Model) (r s : Owners) (x : State) (U : SetE) (q : Owners)
    (k : ℕ) (y : Step) :=
  ∃ t, Rep G U q t y.1 ∧ Trace G.X G.a.n (s ∘ r) y.2 (t ∘ q) ∧ ∃ c d,
    mass (active U (t ∘ q)) G.copies=mass (active U (s ∘ r)) G.copies+c ∧
    G.totalMass y.1=G.totalMass x+d+2*G.a.θ*c ∧ d ≤ k ∧
    Route.Repair.ratio G.a.p*c+G.potential y.1 ≤ G.potential x+2*G.a.b*d
def Space (G : Model) (x : State) (k : ℕ) := 2*(G.totalMass x+k)<2^G.a.b

variable {G : Model} {H U : SetE} {r q s p : Owners} {x : State} {b : Notice} {e : Arc}
  {u : Proposal} {k : ℕ}

theorem execute_ok (h : Rep G H r s x) (hs : H ⊆ G.E) (hu : U ⊆ G.E)
    (hw : Space G x k) (he : ValidEdit G H r s U q p k u) (t : Index) :
    let a := (G.env t,x)
    let y := execute G.a.g G.a.d a u
    Result G r s x U q k y ∧
      (P.execute G.a.g G.a.d).time (a,u)+G.funds y.1 ≤ G.funds x+Route.Patch.cost G.a*k+90 := by
  obtain ⟨hl,hi,hf,hk,tr⟩ := he
  have hd : Route.Patch.increase u.2.2 ≤ k := le_trans (by unfold Route.Patch.work; omega) hk
  have hw' : 2*(G.a.volume x.2+Route.Patch.increase u.2.2)<2^G.a.b :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hd _)).trans_lt hw
  obtain ⟨⟨t',hv,hn,c,hc,hm,hp⟩,ht⟩ := Route.Patch.step_spec G.enough
    (Model.sized hs h.support) (Model.sized hu hf) hi h.board tr hw'
  have ha : active U (p ∘ q)=active U (s ∘ r) := active_eq (B := G.toBase) hu tr.mapping
  rw [Model.loss hu,Model.loss hu,ha] at hc
  refine ⟨⟨t',⟨hl,hi,hv,hf⟩,hn,c,_,hc,hm,hd,hp⟩,?_⟩
  have hh := P.execute_time G.a.g G.a.d (G.env t,x) u
  have ht' := ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _)
  apply le_trans (Nat.add_le_add_right hh _)
  rw [add_right_comm]
  exact Nat.add_le_add_right ht' _

theorem remove_one (h : Rep G H r s x) (hs : H ⊆ G.E) (he : e ∈ H)
    (hw : Space G x (lost G.copies r e+1)) (t : Index) :
    let a := ((G.env t,x),e)
    let y := removeOne G.a.g G.a.d a
    Result G r s x (H.erase e) r (lost G.copies r e+1) y ∧
    (P.removeOne G.a.g G.a.d).time a+G.funds y.1 ≤ G.funds x+G.cost*(lost G.copies r e+2) := by
  have ht := erase_ok h hs he
  obtain ⟨ho,hc⟩ := execute_ok h hs ((erase_subset e H).trans hs) hw ht t
  refine ⟨ho,?_⟩
  have ha := (P.erase_time G.param x e).trans (Nat.mul_le_mul_left _ ht.2.2.2.1)
  have hh := P.remove_time G.a.g G.a.d (G.env t,x) e
  simp only [Model.env,Model.param,removeOne,Model.cost] at *
  ring_nf at *; omega

theorem split_one (h : Rep G H r s x) {t : Index} (ht : Current G.toBase G.a.n H t)
    (hc : Change G.X G.a.n r b q) (hw : Space G x (payMove G H r s q (moved b))) :
    let a := ((G.env t,x),b)
    let k := payMove G H r s q (moved b)
    let y := splitOne G.a.g G.a.d a
    Result G r s x H q k y ∧
    (P.splitOne G.a.g G.a.d).time a+G.funds y.1 ≤ G.funds x+G.cost*(k+1) := by
  obtain ⟨ho,hc'⟩ := execute_ok h ht.sub ht.sub hw (shift_ok h ht hc) t
  refine ⟨ho,?_⟩
  have := P.shift_time h ht hc
  have := P.split_time G.a.g G.a.d (G.env t,x) b
  simp only [splitOne,Model.cost]
  ring_nf at *; omega
end
end WM.Layer
