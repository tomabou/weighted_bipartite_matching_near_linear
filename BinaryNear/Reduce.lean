import BinaryNear.Tight

/-! All subgraphs of a call share its charged size parameter. The caller
executes the size test once before the first weighted reduction. -/
namespace WM.BinaryNear
open Near Machine Machine.Code
noncomputable section

abbrev Fixed := ℕ × Input ℝ → EList
def reduceAt (t : Plan) (x : ℕ × Input ℝ) :=
  Near.run t (x.1,x.2.1.2,seed x.2.1.2,x.2.2)
def Certified (L : ℕ) {f : Fixed} (a : Code ℝ f) (cost : ℕ → ℕ) :=
  ∀ (G : Instance ℝ), Simple G → (∃ m, Perfect G m) → G.m+G.n≤2^L →
    Reduced G (f (L,G.input)) ∧ Potential (f (L,G.input)) ∧ a.time (L,G.input) ≤ cost L

namespace P
def reduceAt (t : Plan) : Code ℝ (BinaryNear.reduceAt t) :=
  (arg.fst.pair (arg.snd.fst.snd.pair
    ((arg.snd.fst.snd.seq Near.P.seed).pair arg.snd.snd))).seq (Near.P.run t)

theorem normal_time (t : Plan) (L : ℕ) (i : Input ℝ) :
    (reduceAt t).time (L,i) ≤
      (Near.P.run t).time (L,i.1.2,seed i.1.2,i.2) + Near.P.seed.time i.1.2 + 90 := by
  unfold reduceAt; scalar_time; omega

theorem certified (t : Plan) {L : ℕ} (h : Near.test t L = true) :
    Certified L (reduceAt t) (Near.normal t) := by
  intro G hs hp hg
  have hz := Near.P.seed_time G.r
  have hr : G.r ≤ 2^L := (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans hg)
  have hb : Near.P.seed.time G.r + 90 ≤ Near.tests t L := by
    unfold Near.tests; omega
  obtain ⟨hs',ht'⟩ := run_spec (safe h) hg hs hp
  refine ⟨hs',engine (ready (safe h) hg hs) hp,(normal_time t L G.input).trans ?_⟩
  rw [Near.normal,add_assoc]
  exact Nat.add_le_add ht' hb

end P
end
end WM.BinaryNear
