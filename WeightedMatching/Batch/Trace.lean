import WeightedMatching.Batch.Update

/-! A finite trace can change the wiring arbitrarily between pulses. Only
the signed and unsigned readouts have to survive those changes. -/
namespace WM.Batch
open Scale
noncomputable section

variable {ι κ P : Type} [DecidableEq ι]

variable {G : System ι P} {F : Finset κ} {L M K j r : ℕ} {S : State ι} {s : Store ι κ}

structure Account (G : System ι P) (L M K : ℕ) (F : Finset κ)
    (j r : ℕ) (S : State ι) (s : Store ι κ) : Prop where
  reach : Reach G M K j S
  rep : Rep M K F S s
  cost : r * eta K + F.card * weight F S s ≤ (F.card:ℝ) * j * eta K

omit [DecidableEq ι] in
theorem initial_account (b : Setup G L M K) :
    Account G L M K F 0 0 (State.start G) initial := by
  refine ⟨.start,.initial _ _ (by linarith [b.largeR]) b.oneR,?_⟩
  simp [weight_zero]

theorem Account.next {q : Query P} {d : ArrayT ι κ} {H : Finset ι}
    (h : Account G L M K F j r S s)
    (b : Setup G L M K) (hf : 0 < F.card) (ha : Answer G K S q) (hγ : 0 < q.gamma)
    (hd : Pulse G M K F S q d) (hr : Reports K F S (add s d) H) :
    Account G L M K F (j+1) (r+H.card)
      (after L M F S (add s d) H) (reset F (add s d) H) := by
  have hv := (h.reach.invariant b).valid
  refine ⟨.next h.reach (advance b hv hf h.rep ha hγ hd hr),after_rep b h.rep hd.good,?_⟩
  have hc := charge b hv h.rep hd hr
  push_cast
  linarith only [hc,h.cost]

theorem Account.count (h : Account G L M K F j r S s) (b : Setup G L M K) : r ≤ F.card * j := by
  have hz := weight_nn (h.reach.invariant b).valid b.pos h.rep.good
  have hn : (0:ℝ) ≤ F.card * weight F S s := by positivity
  have hr : (r:ℝ) ≤ F.card * (j:ℝ) :=
    le_of_mul_le_mul_right ((le_add_of_nonneg_right hn).trans h.cost) (eta_pos b.oneR)
  exact_mod_cast hr

end
end WM.Batch
