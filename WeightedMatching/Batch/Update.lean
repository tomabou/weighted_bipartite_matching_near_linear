import WeightedMatching.Batch.Counter
import WeightedMatching.Scale.Iteration

/-! Reset on the reported set, and an amortized estimate in units of
η. No per-step enumeration of the unreported edges is assumed. -/
namespace WM.Batch
open Scale Round
noncomputable section

variable {ι κ P : Type} [DecidableEq ι] {G : System ι P}
    {F : Finset κ} {S : State ι} {s : Store ι κ} {L M K : ℕ}
    {d : ArrayT ι κ} {H : Finset ι} {q : Query P}

def reset (F : Finset κ) (s : Store ι κ) (H : Finset ι) : Store ι κ :=
  ⟨fun e => if e ∈ H then read F s e else s.saved e,
   fun e => if e ∈ H then (fun _ => Tick.zero) else s.C e⟩

def after (L M : ℕ) (F : Finset κ) (S : State ι) (s : Store ι κ) (H : Finset ι) : State ι :=
  refresh S L M H fun e => if e ∈ S.live then read F s e else S.s e

theorem after_rep (b : Setup G L M K) (hp : Rep M K F S s) (hd : Sound S.live F d) :
    Rep M K F (after L M F S (add s d) H) (reset F (add s d) H) := by
  have hs := add_sound hp.good hd
  constructor
  · intro e he i hi
    by_cases hh : e ∈ H
    · simpa only [reset,if_pos hh] using Tick.good_zero
    · simpa only [reset,if_neg hh] using hs e (Finset.mem_filter.mp he).1 i hi
  · intro e he
    have he' := (Finset.mem_filter.mp he).1
    by_cases hh : e ∈ H
    · simp [read,reset,hh,after,refresh,he',Tick.total,Tick.zero]
    · simp [read,reset,hh,after,refresh,he']
  · intro e he
    obtain ⟨he',hu⟩ := Finset.mem_filter.mp he
    by_cases hh : e ∈ H
    · simp only [after,refresh,reset,if_pos hh,if_pos he']
      apply coefficient_reset b
      simpa only [if_pos he'] using hu.resolve_left (not_not.mpr hh)
    · simpa only [after,refresh,reset,if_neg hh] using hp.tight _ he'

theorem advance (b : Setup G L M K) (hv : Valid G M K S) (hc : 0 < F.card)
    (hp : Rep M K F S s) (ha : Answer G K S q) (hγ : 0 < q.gamma)
    (hd : Pulse G M K F S q d) (hr : Reports K F S (add s d) H) :
    Step G M K S (after L M F S (add s d) H) q H := by
  have hs := add_sound hp.good hd.good
  refine ⟨ha,hγ,?_,?_,fun e he => ((hr e).mp he).1,fun _ => Finset.mem_filter,?_,?_⟩
  · apply le_trans _ hd.error
    apply Finset.sum_le_sum
    intro e he
    simp only [after,refresh,if_pos he,read_add,hp.val _ he,add_sub_cancel_left,le_rfl]
  · intro e he
    simp only [after,refresh,if_neg he]
  · intro e _ hn
    simp only [after,refresh,if_neg hn]
  · apply refresh_valid b hv
    intro e he hn
    rw [if_pos he]
    exact (hp.tight _ he).rel b.pos b.oneR
      (hr.unseen hc (hv.nonneg b.pos _ he) hs he hn)

theorem charge_reset (b : Setup G L M K) (hv : Valid G M K S) (hs : Sound S.live F s.C)
    (hr : Reports K F S s H) :
    H.card * eta K + F.card * weight F (after L M F S s H) (reset F s H) ≤
      F.card * weight F S s := by
  let v := fun e => (F.card:ℝ) * (S.w e * (Tick.total F (s.C e)).mass)
  have hsub : H ⊆ S.live := fun e he => ((hr e).mp he).1
  have h₁ : H.card * eta K ≤ ∑ e ∈ H, v e := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s := H) (f := fun _ => eta K) (g := v)
        (fun e he => hr.spent (hv.nonneg b.pos e (hsub he)) hs he)
  have h₂ : (F.card:ℝ) * weight F (after L M F S s H) (reset F s H) =
      ∑ e ∈ S.live \ H, v e := by
    rw [weight,dot,Finset.mul_sum]
    symm
    have h' : S.live \ H ⊆ (after L M F S s H).live := fun _ he =>
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1,.inl (Finset.mem_sdiff.mp he).2⟩
    have h₃ : ∀ e ∈ (after L M F S s H).live, e ∉ S.live \ H →
        (F.card:ℝ) * ((after L M F S s H).w e * (Tick.total F ((reset F s H).C e)).mass) = 0 := by
      intro e he hn
      have hh : e ∈ H := by
        by_contra h
        exact hn (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he).1,h⟩)
      simp [reset,hh,Tick.total,Tick.zero]
    rw [← Finset.sum_subset h' h₃]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [v,after,refresh,reset,if_neg (Finset.mem_sdiff.mp he).2]
  rw [h₂,weight,dot,Finset.mul_sum]
  exact (add_le_add h₁ le_rfl).trans_eq ((add_comm _ _).trans (Finset.sum_sdiff hsub))

theorem charge (b : Setup G L M K) (hv : Valid G M K S) (hp : Rep M K F S s)
    (hd : Pulse G M K F S q d) (hr : Reports K F S (add s d) H) :
    H.card * eta K + F.card * weight F (after L M F S (add s d) H) (reset F (add s d) H) ≤
      F.card * weight F S s + F.card * eta K := by
  apply (charge_reset b hv (add_sound hp.good hd.good) hr).trans
  rw [weight_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hd.charge) (by positivity)

end
end WM.Batch
