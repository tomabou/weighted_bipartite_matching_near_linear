import WeightedMatching.Roll.Ask
import WeightedMatching.Roll.Edit

/-! The recursive construction discharges the entire dynamic interface for
one additional level. A rebuild is paid for by the preceding j edge edits.
Gain updates never force a rebuild. -/
namespace WM.Roll
open Stage Epoch Finset
noncomputable section
variable {A σ : Type}

def impl (D : ℕ) (Q : Impl A σ) : Impl (Epoch.Params A) (State A σ) where
  start := ⟨_,P.launch D Q⟩
  wipe := ⟨_,P.wipe Q⟩
  remove := ⟨_,P.edit D Q (removing D Q)⟩
  add := ⟨_,P.edit D Q (adding D Q)⟩
  raise := ⟨_,P.raise D Q⟩
  ask := ⟨_,P.ask D Q⟩

theorem spec {c : Plan} {f : Fees} {i : A} {Q : Impl A σ} {R : Stage.Inv σ} {loss : ℝ}
    (hc : c.Sound) (hs : Spec c.child f loss Q i R) :
    Spec c.parent (c.fees f) (c.loss loss) (impl c.D Q) (c.param i) (valid c f i R) := by
  refine ⟨c.loss_nn hs.nonneg,fun h => h.bound,fun h => h.above hs,?_,
    fun h => h.wipe hc hs,?_,?_,fun h => h.raise hc hs,fun h => h.ask hc hs⟩
  · intro E z s hb hz hl g l
    apply (launch_spec hc hs hb hz hl g l).weaken
    change (P.launch c.D Q).time (c.param i,l,g,z)+c.launch f ≤
      (P.launch c.D Q).time (c.param i,l,g,z)+(c.launch f+1000)
    omega
  · intro E g s x v e h he l
    exact h.edit hc hs (Q:=removing c.D Q) (e:=e) Subset.rfl
      (fun hx _ => hx.remove hc hs he) l
  · intro E g s x v e h he hb l
    exact h.edit hc hs (Q:=adding c.D Q) (e:=e) ((erase_subset ..).trans (subset_insert ..))
      (fun hx hu => hx.add hc hs hu he hb) l
end
end WM.Roll
