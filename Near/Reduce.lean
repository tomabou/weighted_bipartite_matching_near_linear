import Near.Test
import Near.Measure
import WeightedMatching.Tight.Programs

/-! A reduction with only an existential feasibility assumption.
The diagonal list is materialized by a charged program. -/
namespace WM.Near
open Machine Machine.Code
open Root (ListE Graph)
noncomputable section

def reduce (t : Plan) (i : Input ℝ) : ListE :=
  let L := level i
  if test t L then run t (L,i.1.2,seed i.1.2,i.2) else Tight.reduce i
def tests (t : Plan) (L : ℕ) := fee t L+500*2^L+700
def normal (t : Plan) (L : ℕ) := cost t L + setupFee t L + tests t L
def charge (t : Plan) (L : ℕ) :=
  if test t L then normal t L else 1200*(2^L+1)^3+tests t L

namespace P
def seed : Code ℝ Near.seed :=
  (arg.pair ((atom .nil).pair (atom .nil))).seq Mirror.P.links
def reduce (t : Plan) : Code ℝ (Near.reduce t) :=
  level.extend (branch (arg.snd.seq (test t))
    ((arg.snd.pair (arg.fst.fst.snd.pair ((arg.fst.fst.snd.seq seed).pair arg.fst.snd))).seq
      (run t)) (arg.fst.seq Tight.P.reduce))

theorem seed_time (r : ℕ) : seed.time r ≤ 130*r + 40 := by
  have := Mirror.P.links_time (W:=ℝ) (r,[],[])
  unfold seed; scalar_time; dsimp only at this; omega

theorem fast_time {t : Plan} {i : Input ℝ} (ht : Near.test t (Near.level i)=true) :
    (reduce t).time i ≤ (run t).time (Near.level i,i.1.2,Near.seed i.1.2,i.2)+
      level.time i+(test t).time (Near.level i)+seed.time i.1.2+90 := by
  unfold reduce; scalar_time; rw [if_pos ht]; omega
theorem small_time {t : Plan} {i : Input ℝ} (ht : Near.test t (Near.level i)=false) :
    (reduce t).time i ≤ Tight.P.reduce.time i+level.time i+
      (test t).time (Near.level i)+55 := by
  unfold reduce; scalar_time; rw [if_neg (by rw [ht]; decide)]; omega
end P

variable {t : Plan} {G : Graph}

theorem spec (t : Plan) (hs : Simple G) (hp : ∃ E, Perfect G E) :
    Reduced G (reduce t G.input) ∧ (P.reduce t).time G.input ≤ charge t (level G.input) := by
  let i := G.input
  let L := level i
  have hg : G.m+G.n≤2^L := (parameters hp).1
  have ht : P.level.time i≤290*2^L+310 :=
    (P.level_time i).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 290 hg) _)
  have hc := P.test_time t L
  have hr : i.1.2 ≤ 2^L := ((show G.r ≤ G.n from Nat.le_add_left _ _)).trans ((Nat.le_add_left _ _).trans hg)
  have hm := P.seed_time i.1.2
  change Reduced G (reduce t i) ∧ (P.reduce t).time i ≤ charge t L
  have hbudget : P.level.time i+(P.test t).time L+P.seed.time i.1.2+90≤tests t L := by
    unfold tests; generalize (2:ℕ)^L=N at *; omega
  cases h : test t L with
  | true =>
    obtain ⟨hs',hw⟩ := run_spec (safe h) hg hs hp
    constructor
    · exact (show reduce t i=run t (L,G.r,seed G.r,G.edges) from if_pos h).symm ▸ hs'
    · apply (P.fast_time (i:=i) h).trans
      rw [charge,if_pos h,normal,add_assoc,add_assoc,add_assoc]
      exact Nat.add_le_add hw (by dsimp only [L] at hbudget ⊢; omega)
  | false =>
    have ha : G.m≤2^L := (Nat.le_add_right _ _).trans hg
    obtain ⟨m,hp⟩ := hp
    have hw := (Tight.P.reduce_time hp).trans
      (Nat.mul_le_mul_left 1200 (Nat.pow_le_pow_left (Nat.add_le_add_right ha 1) 3))
    have hn : ¬test t L=true := by rw [h]; decide
    constructor
    · exact (show reduce t i=Tight.reduce G.input from if_neg hn).symm ▸ Tight.correct hp
    · apply (P.small_time (i:=i) h).trans
      rw [charge,if_neg hn,add_assoc,add_assoc]
      exact Nat.add_le_add hw (by dsimp only [L] at hbudget ⊢; omega)

theorem normal_bound (t : Plan) :
    Growth.Bound t.D t.degree (normal t) := by
  have hh := (fee_bound t).add ((Chain.pow_bound t.Dpos).times 500)
  exact (((cost_bound t).add (setup_bound t)).add (hh.plus 700)).cast
    (by unfold Plan.degree; omega)

theorem uniform (t : Plan) :
    ∃ C : ℕ, ∀ L : ℕ, (charge t L)^t.p ≤ C*(2^L)^(t.p+1) := by
  obtain ⟨a,ha⟩ := (normal_bound t).compare t.Dpos t.slack
  obtain ⟨b,hb⟩ := passes_eventually t
  let S := ∑ i ∈ Finset.range (a+b), (charge t i)^t.p
  refine ⟨1+S,fun L => ?_⟩
  by_cases hL : a+b≤L
  · rw [show charge t L = normal t L from if_pos (hb L (by omega))]
    exact (ha L (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  · have hs : (charge t L)^t.p ≤ S :=
      Finset.single_le_sum (f:=fun i => (charge t i)^t.p) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    exact hs.trans ((Nat.le_add_left _ 1).trans (Nat.le_mul_of_pos_right _ (by positivity)))

end
end WM.Near
