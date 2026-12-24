import WeightedMatching.Game.Protocol

namespace WM.Route.Game
open Greedy (Pair)
open Finset

variable {x : Env} {V : Verts} {i : ℕ} {s : State} {g l : Links} {p : Phase}
  {w : List ℕ} {r : Pair} {a : Proposal} {F : Finder}

theorem Enabled.legal (hw : Site (bits x) (lg x) w) (ht : History w.toFinset i s.1)
    (h : Enabled x w.toFinset i s a) : Legal x w.toFinset i s (present (bits x) w a) := by
  cases a with
  | inl u =>
    change Account _ _ _ _ ∧ Ordinary _ _ u at h
    obtain ⟨hs,hu⟩ := pad_correct hw h.2.valid
    refine ⟨hs,fun m hm => ⟨ht.add (hm.cover hs),?_⟩⟩
    have he := hm.forced hs hu
    rw [List.toFinset_card_of_nodup h.2.valid.nodup] at he
    exact h.1.next hw.positive hw.small hw.log (hm.cover hs)
      (h.2.large.trans (Nat.mul_le_mul_left _ he)) h.2.sparse
  | inr p =>
    change Finishing _ _ _ _ _ at h
    have hf := h.stage.force_ok
    obtain ⟨hs,hu⟩ := pad_correct hw (show Accepts _ (force p) from ⟨hf.1,hf.2.1,hf.2.2⟩)
    exact ⟨hs,fun m hm => ⟨ht.add (hm.cover hs),
      h.next ht.inside hw.bounded hw.small hs hm hu⟩⟩

theorem Prepared.enable (h : Prepared x V g a) (hc : Account V (lg x) i g)
    (hk : 2 ≤ lg x) (s : State) (hs : s.1 = g) : Enabled x V i s a := by
  subst g
  cases a with
  | inl u => exact ⟨hc,h⟩
  | inr p =>
    change Stage _ _ _ _ p ∧ p.2.2 = 1 at h
    have hh := hc.rounds hk
    refine ⟨h.1,.inr ⟨0,Nat.zero_le _,by rw [pow_zero,h.2],by omega,?_⟩⟩
    intro he; rw [h.2]; exact List.length_pos_of_ne_nil he

theorem valid_request (hw : Site (bits x) (lg x) w)
    (ha : Active x w.toFinset i s)
    (hF : Prepared x w.toFinset s.1 (F (x,w,s.1))) :
    Legal x w.toFinset i s (request F (x,w,s)) := by
  apply Enabled.legal hw ha.history
  have hm := ha.mode
  dsimp only
  cases he : s.2 with
  | none =>
    rw [he,Option.elim_none] at hm
    exact hF.enable hm hw.log s rfl
  | some p =>
    rw [he,Option.elim_some] at hm
    exact hm

end WM.Route.Game
