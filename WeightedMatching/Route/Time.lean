import Mathlib.Tactic.Ring
import WeightedMatching.Route.Costs

namespace WM.Route
open Machine Machine.Code Trie
noncomputable section
variable {x : Settings} {V : Verts} {E : Edges} {l : Source} {t : Slots} {s : State} {B : ℕ}

namespace P

theorem fuel_time (a : Input) : fuel.time a ≤ 15*a.2.2.1.length+150 := by
  have := len_le (W := ℝ) arg.snd.snd.fst a
  unfold fuel
  simp only [nat_time,arg,fst,snd,binary,extend,time_seq,time_pair,time_atom,WM.Machine.Op.steps] at *
  omega

end P

theorem fuel_le (H B S : ℕ) :
    fuel H B S ≤ 10*(H+1)*(B+S+1) := by unfold fuel; ring_nf; omega

end
end WM.Route
