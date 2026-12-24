import WeightedMatching.HK.Bound
import WeightedMatching.Answers
import Mathlib.Tactic.Ring

/-!
# Unweighted perfect matching with a square-root bound

The certificate is a matching of original numbered records or a proof
of infeasibility. Both phases, all scratch-space initialization, and
output traversal are included.
-/
namespace WM.HK
open Machine Machine.Code

variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {G : Instance W}

namespace P

theorem work_spec (hb : G.l = G.r) (s : RAM W) :
    let d := job G
    Feasible G (HK.work d s).1 ∧
      work.time d s ≤ 800*(HK.firstLimit d + HK.lastLimit d)+240*G.l+225*G.m+630 := by
  intro d
  let t := HK.setup d.2.1 d.2.2 s
  obtain ⟨⟨us,v,he,hr⟩,ht⟩ := attempt_spec hb s
  obtain ⟨ho,hs⟩ := second_spec hb hr
  change HK.attempt d t = (.inr us,v) at he
  change attempt.time d t ≤ 800*HK.firstLimit d+150 at ht
  change second.time (d,.inr us) v ≤ 800*HK.lastLimit d+155*G.l+110*G.m+400 at hs
  have hu := setup_time d.2.1 d.2.2 s
  rw [show d.2.1.length = G.l from List.length_range] at hu
  change setup.time d.2 s ≤ 85*G.l+115*G.m+30 at hu
  constructor
  · change Feasible G (HK.second d (HK.attempt d t).1 (HK.attempt d t).2).1
    rw [he]
    exact ho
  · unfold work
    cell_time
    rw [show HK.setup d.2.1 d.2.2 s = t from rfl,he,Nat.mul_add]
    dsimp only
    omega

theorem gate_time (i : Input W) (m : ℕ) : test.time (i,m) ≤ 34 := by
  unfold test
  cell_time
  omega

end P

omit [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W] in
theorem edges_sqrt (G : Instance W) : G.m ≤ G.m * Nat.sqrt (min G.n (2*G.m)) := by
  by_cases hz : G.edges = []
  · simp [Instance.m,hz]
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ hz
  have hp : 0 < G.n := by
    have := G.bounds _ he
    unfold Instance.n
    omega
  have hm : 0 < G.m := List.length_pos_of_ne_nil hz
  exact Nat.le_mul_of_pos_right _ (Nat.sqrt_pos.mpr (by omega))

omit [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W] in
theorem total_rate (G : Instance W) (hl : G.l ≤ G.m) :
    let d := job G
    800*(firstLimit d+lastLimit d)+313*G.l+240*G.m+800 ≤
      60000*rate G.n G.m := by
  intro d
  have hm := edges_sqrt G
  have hs : G.l.sqrt ≤ Nat.sqrt (min G.n (2*G.m)) :=
    Nat.le_sqrt.mpr ((Nat.sqrt_le _).trans (le_min (Nat.le_add_right _ _) (by omega)))
  have ha := Nat.mul_le_mul hl hs
  have hb := Nat.mul_le_mul_left G.m hs
  have hc : G.l.sqrt ≤ G.l := Nat.sqrt_le_self _
  change 800 * (2 * initialCredit G.m G.l (height G.l) + G.l + 1 +
    limit G.m G.l 1 (height G.l)) + _ + _ + _ ≤ _
  unfold rate limit initialCredit height
  ring_nf at ha hb hm ⊢
  omega

namespace P

theorem solve_spec (G : Instance W) (s : RAM W) :
    Feasible G (HK.solve G.input s).1 ∧ solve.time G.input s ≤ 60000*rate G.n G.m := by
  have hn := len_le (arg.snd (Γ := Input W) (W := W)) G.input
  have ht := gate_time G.input G.m
  have hh : G.input.2.length = G.m := rfl
  simp only [arg,snd,time_seq,time_atom,WM.Machine.Op.steps,hh] at hn
  unfold HK.solve
  rw [hh,HK.gated]
  unfold solve gated
  cell_time
  rw [hh]
  split
  · rename_i ha
    have he : G.l = G.r ∧ G.l ≤ G.m := by
      simpa only [allowed,Instance.input,Bool.and_eq_true,decide_eq_true_eq] using ha
    obtain ⟨ho,hw⟩ := work_spec he.1 s
    have hp := plan_time G.input G.m
    change plan.time (G.input,G.m) ≤ 73*G.l+80 at hp
    refine ⟨ho,le_trans ?_ (total_rate G he.2)⟩
    change work.time (HK.plan G.input G.m) s ≤ _ at hw
    omega
  · rename_i ha
    refine ⟨rejected G ha,?_⟩
    have hm := edges_sqrt G
    unfold rate
    omega

end P

end WM.HK
