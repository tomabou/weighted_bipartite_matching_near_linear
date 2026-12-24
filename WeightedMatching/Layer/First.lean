import WeightedMatching.Layer.Update

namespace WM.Layer
open Route.Refine Route.Cut Finset Machine Machine.Code
open Route.Patch (only)
noncomputable section

abbrev Init := Environment × ℕ × List ℕ × ℕ
def initial (d : ℕ) (u : Init) : State :=
  let n := u.1.1.2.1
  let i := u.2.1
  let vs := u.2.2.1
  ((assign n .empty i vs,single n i vs),
    Route.Patch.start d u.1.1.1.1 i vs.length (u.1.1.1.2*(vs.length+2*u.2.2.2)))

def Model.init (G : Model) := G.a.θ*volume G.weight G.X
def Model.firstCost (G : Model) := Route.Patch.startup G.a*rate G + 2600*(G.a.n+1)
namespace P
def initial (d : ℕ) : Code ℝ (Layer.initial d) :=
  let n := arg.fst.fst.snd.fst
  let i := arg.snd.fst
  let vs := arg.snd.snd.fst
  let m := arg.snd.snd.snd
  let s := (n.pair ((atom .empty).pair (i.pair vs))).seq Route.Refine.P.assign
  let t := (n.pair (i.pair vs)).seq Route.Refine.P.single
  let u := arg.fst.fst.fst.snd.binary (vs.len.binary ((nat 2).binary m .mulI) .plusI) .mulI
  (s.pair t).pair ((arg.fst.fst.fst.fst.pair (i.pair (vs.len.pair u))).seq (Route.Patch.P.start d))
theorem initial_time (G : Model) (t : Index) (i : ℕ) (vs : List ℕ) (m : ℕ) :
    (initial G.a.d).time (G.env t,i,vs,m) ≤
      (Route.Patch.P.start G.a.d).time (G.a.p,i,vs.length,G.a.θ*(vs.length+2*m))+
      1200*(G.a.n+1)*(vs.length+1) := by
  have := Route.Refine.P.assign_time G.a.n .empty i vs
  have := Route.Refine.P.single_time G.a.n i vs
  have := (arg (Γ:=Init) (W:=ℝ)).snd.snd.fst.len_le (G.env t,i,vs,m)
  simp only [initial,Model.env,Model.param,Route.Block.Setup.index,arg,fst,snd,binary,time_seq,
    time_pair,time_atom,WM.Machine.Op.steps,nat_time] at *
  ring_nf at *; omega
end P

variable {G : Model} {H : SetE} {I : Index} {N i : ℕ} {vs : List ℕ}
@[simp] theorem active_only (H : SetE) (i : ℕ) : active H (only i) = ∅ := by simp [active,only]
@[simp] theorem used_only (G : Model) (H : SetE) (i : ℕ) : used G H (only i) 0=0 := by simp [used,mass]
@[simp] theorem fiber_only (X : Route.Verts) (i : ℕ) : fiber X (only i) i=X := by simp [fiber,only]
theorem Budget.base (h : Budget G N) : 1+G.init ≤ rate G*N := by
  have := h.cover; have hn := h.positive; have ht := G.a.ok.factor
  have := Nat.mul_le_mul_left G.a.θ (show G.X.card+2*G.E.card ≤ 2*N by omega)
  have := Nat.mul_pos ht hn
  rw [Model.init,G.total,rate]; ring_nf at *; omega

theorem Budget.lock (h : Budget G N) (i : ℕ) :
    1+G.init+Layer.lock G G.E (only i) (only 0) ≤ allot G N 0 0 := by
  have hp := h.cover; have hn := h.positive; have ht := G.a.ok.factor
  have hs := (reserve_bound h.space (only i) G.weight).trans
    (Nat.mul_le_mul_left _ (G.total.trans_le (show G.X.card+2*G.E.card ≤ 2*N by omega)))
  have := Nat.mul_le_mul_left (8*G.a.θ) hs
  have := Nat.mul_le_mul_left G.a.θ (show G.X.card+2*G.E.card ≤ 2*N by omega)
  have := Nat.le_mul_of_pos_left N ht
  simp only [Model.init,G.total,Layer.lock,active_only,energy,sum_empty,allot]
  ring_nf at *; omega

structure Listing (G : Model) (vs : List ℕ) (i : ℕ) : Prop where
  nonempty : G.X.Nonempty
  fit : i < 2^G.a.n
  unique : vs.Nodup
  eq : vs.toFinset=G.X
  fits : Trie.Fits G.a.n vs

theorem Listing.length (h : Listing G vs i) : vs.length=G.X.card :=
  (List.toFinset_card_of_nodup h.unique).symm.trans (congrArg card h.eq)

theorem initial_spec (h : Budget G N) (hv : Listing G vs i) (t : Index) :
    let input := (G.env t,i,vs,G.E.card)
    let x := initial G.a.d input
    Account G N G.E (only i) (only 0) 0 0 (1+G.init) x ∧
      (P.initial G.a.d).time input+G.funds x ≤ G.firstCost*N := by
  have hf : Route.Tally.Fit G.a.n (names G.X (only i)) := by
    rw [Route.Patch.only_names _ hv.nonempty]
    intro v hv'; rw [mem_singleton.mp hv']; exact hv.fit
  have hi : (G.world (only i) G.E).A i = G.X.card := congrArg card (fiber_only G.X i)
  have hc := Model.sized (G:=G) (H:=G.E) Subset.rfl hf
  obtain ⟨ho,hm,hs,ht⟩ := Route.Patch.start_spec (i:=i) hc
    (Route.Patch.only_names _ hv.nonempty _) (by simp [Model.world,Model.units])
    (u:=G.init) (by simp [Model.world,Model.pad,Model.init])
    ((Nat.mul_le_mul_left 2 h.base).trans_lt h.room)
  rw [hi] at ho hm hs ht
  have hx := P.initial_time G t i vs G.E.card
  have he : G.a.θ*(vs.length+2*G.E.card)=G.init := by rw [hv.length,Model.init,G.total]
  rw [he,hv.length] at hx
  have hu : initial G.a.d (G.env t,i,vs,G.E.card)=
      ((assign G.a.n .empty i vs,single G.a.n i vs),Route.Patch.start G.a.d G.a.p i G.X.card G.init) := by
    simp only [initial,Model.env,Model.param,Route.Block.Setup.index,hv.length,Model.init,G.total]
  dsimp only; rw [hu]
  refine ⟨⟨⟨?_,?_,ho,hf⟩,Subset.rfl,by simp [small],?_,?_,?_⟩,?_⟩
  · intro v hv'
    have hmem := List.mem_toFinset.mp (hv.eq.symm ▸ hv' : v ∈ vs.toFinset)
    simp only [read_assign hv.fits (hv.fits v hmem),if_pos hmem,only]
  · rw [← hv.eq]; exact index_single hv.fits i
  · change _ + Layer.lock G G.E (only i) (only 0) ≤ allot G N _ (used G G.E (only 0) 0)
    rw [used_only,used_only]; exact h.lock i
  · simpa only [Model.totalMass,Nat.mul_zero,add_zero,show only 0 ∘ only i=only 0 from rfl,
      used_only] using hm.le
  · simp only [Model.potential,show only 0 ∘ only i=only 0 from rfl,used_only,mul_zero,zero_add]
    exact hs
  · have hv' := Nat.mul_le_mul_left (Route.Patch.startup G.a) h.base
    have hn := h.positive; have hc := h.cover
    have := Nat.mul_le_mul_left (1200*(G.a.n+1)) (show G.X.card+1 ≤ 2*N by omega)
    simp only [Model.funds,Model.firstCost]
    ring_nf at hv' this ht hx ⊢; omega

end
end WM.Layer
