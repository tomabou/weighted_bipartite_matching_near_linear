import WeightedMatching.Layer.First

namespace WM.Layer
open Route.Refine Route.Cut Finset Machine Machine.Code
open Route.Patch (only)
noncomputable section
abbrev Opening := Init × List Notice
def launch (g d : ℕ) (u : Opening) : Step :=
  replay g d (u.1.1,(initial d u.1,[]),u.2)
def Model.unitCost (G : Model) := G.firstCost+(G.cost+300)*rate G+300
namespace P
def launch (g d : ℕ) : Code ℝ (Layer.launch g d) :=
  (arg.fst.fst.pair (((arg.fst.seq (initial d)).pair (atom .nil)).pair arg.snd)).seq (replay g d)
theorem launch_time (g d : ℕ) (u : Opening) :
    (launch g d).time u ≤ (initial d).time u.1 +
      (replay g d).time (u.1.1,(Layer.initial d u.1,[]),u.2)+40 := by
  unfold launch; scalar_time; omega
end P

variable {G : Model} {I : Index} {N i : ℕ} {vs : List ℕ} {l : List Notice} {q : Owners}

theorem launch_spec (h : Budget G N) (ht : Current G.toBase G.a.n G.E I)
    (hv : Listing G vs i) (hi : small G N G.E q 0) (hl : Trace G.X G.a.n (only i) l q) :
    let input := ((G.env I,i,vs,G.E.card),l)
    let y := launch G.a.g G.a.d input
    ∃ u, Stable G N G.E q y.1 u ∧ u.d=0 ∧ u.f=0 ∧ Trace G.X G.a.n (only 0) y.2 (u.s ∘ q) ∧
      (P.launch G.a.g G.a.d).time input+balance G N q y.1 u ≤ G.unitCost*N := by
  let z : Init := (G.env I,i,vs,G.E.card)
  obtain ⟨ha,hp⟩ := initial_spec h hv I
  obtain ⟨s,k,hs,hq,hj⟩ := replay_spec (a:=(initial G.a.d z,[])) h ht ha
    (v:=only 0) (.refl ..) hi hl
  let u : Stats := ⟨s,0,0,k⟩
  let input := (z,l)
  have hu : Stable G N G.E q (launch G.a.g G.a.d input).1 u := hs
  refine ⟨u,hu,rfl,rfl,hq,?_⟩
  have ht' := P.launch_time G.a.g G.a.d input
  have hc := hu.cap h
  have := h.positive
  simp only [u,input,z,launch,balance,cap,Model.unitCost,List.length_nil] at hc ht' hj ⊢
  rw [add_mul _ 300 N,add_mul G.firstCost,mul_assoc (G.cost+300)]
  omega

end
end WM.Layer
