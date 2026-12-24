import WeightedMatching.Layer.EditCode
namespace WM.Layer
open Route.Refine Route.Cut Finset Machine Machine.Code
noncomputable section

variable {G : Model} {H : SetE} {r q s : Owners} {t : Index} {x : State} {b : Notice} {e : Arc}
theorem selected (ht : Current G.toBase G.a.n H t) (hc : Change G.X G.a.n r b q) :
    let u := select G.a.n t b.2.2
    b.2.2.length + u.2.length ≤ u.1 ∧ u.1=volume G.weight (moved b) := by
  obtain ⟨ha,hn,he⟩ := ht.select hc.distinct hc.subX
  have hh := (mass_mono ones (filter_subset_filter (fun e => L e ∈ moved b ∨ R e ∈ moved b) ht.sub)).trans
    (weigh G.E (moved b) ones)
  have hv : (touch H (moved b)).card ≤ volume (degree G.E ones id) (moved b) := by
    simpa [mass,ones,touch] using hh
  refine ⟨?_,by rw [G.weight_eq,moved,List.toFinset_card_of_nodup hc.distinct]; exact ha⟩
  rw [← List.toFinset_card_of_nodup hn,he,ha]
  exact Nat.add_le_add_left hv _

theorem payMove_lower (G : Model) (H : SetE) (r s q : Owners) (V : Route.Verts) :
    volume G.weight V ≤ payMove G H r s q V :=
  (Nat.le_mul_of_pos_left _ (show 0<4*G.a.θ by have := G.a.ok.factor; omega)).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

namespace P
theorem shift_base (a : Task) (b : Notice) :
    let n := a.1.1.2.1
    let k := a.1.1.2.2.1
    let l := Layer.select n a.1.2 b.2.2
    let w := Route.Patch.work (Layer.shift (a,b)).2.2
    shift.time (a,b) ≤ select.time (n,a.1.2,b.2.2) +
      5500*(n+k+1)*(b.2.2.length+l.2.length+w+1) := by
  let i := Route.Refine.read a.1.1.2.1 a.2.2.2.1 b.1
  have := Route.Refine.P.read_time a.1.1.2.1 a.2.2.2.1 b.1
  have := info_time a b i
  have := patch_time a b i (Layer.info ((a,b),i))
  simp only [shift,Layer.shift,extend,time_seq,time_pair,arg,fst,snd,time_atom,WM.Machine.Op.steps,i,Layer.info] at *
  ring_nf at *; omega

theorem shift_time (h : Rep G H r s x) (ht : Current G.toBase G.a.n H t)
    (hc : Change G.X G.a.n r b q) :
    shift.time ((G.env t,x),b) ≤ 13000*(G.a.n+G.k+1)*(payMove G H r s q (moved b)+1) := by
  have hw := (shift_ok h ht hc).2.2.2.1
  have hs := select_time ht (show b.2.2.toFinset ⊆ G.X from hc.subX)
  obtain ⟨hl,he⟩ := selected ht hc
  have hh := he.trans_le (payMove_lower G H r s q (moved b))
  apply (shift_base _ _).trans
  let v := payMove G H r s q (moved b)
  apply le_trans (Nat.add_le_add (hs.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hh 1)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add (hl.trans hh) hw) 1)))
  unfold Model.env Model.param; dsimp only; ring_nf; omega

theorem execute_time (g d : ℕ) (x : Task) (u : Proposal) :
    (execute g d).time (x,u) ≤ (Route.Patch.P.step g d).time ((x.1.1.1,u.1.2),x.2.2,u.2.1,u.2.2)+90 := by
  unfold execute; scalar_time; simp only [Prod.mk.eta]; omega
theorem remove_time (g d : ℕ) (a : Task) (e : Arc) :
    (removeOne g d).time (a,e) ≤ erase.time (a.1.1.2,a.2,e)+
      (execute g d).time (a,Layer.erase a.1.1.2 a.2 e)+40 := by
  unfold removeOne; scalar_time; omega
theorem split_time (g d : ℕ) (a : Task) (b : Notice) :
    (splitOne g d).time (a,b) ≤ shift.time (a,b)+(execute g d).time (a,Layer.shift (a,b))+20 := by
  unfold splitOne; scalar_time; omega
end P

end
end WM.Layer
