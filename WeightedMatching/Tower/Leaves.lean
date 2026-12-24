import WeightedMatching.Tower.Run

namespace WM.Tower
open Layer Route.Refine Finset Machine Machine.Code
open Route.Patch (only)
noncomputable section
def first (vs : List ℕ) := vs.head?.getD 0
def singles (i : ℕ) (vs : List ℕ) : List Notice := vs.map fun j => (i,j,[j])
def leaves (vs : List ℕ) := singles (first vs) vs.tail

variable {X : Route.Verts} {n i : ℕ} {vs : List ℕ} {r : Owners}
theorem synthetic (hf : Route.Tally.Fit n X) (hi : i ∈ X)
    (hl : vs.toFinset ⊆ X) (hn : (i::vs).Nodup) (hr : ∀ v ∈ X, r v=if v ∈ vs then i else v) :
    Trace X n r (singles i vs) id := by
  induction vs generalizing r with
  | nil =>
    exact .nil (fun v hv => by simp [hr _ hv])
  | cons j vs ih =>
    obtain ⟨hi',hj⟩ := List.nodup_cons.mp hn
    obtain ⟨hj',hv⟩ := List.nodup_cons.mp hj
    obtain ⟨he,hi'⟩ := not_or.mp (fun h => hi' (List.mem_cons.mpr h))
    have hx : j ∈ X := hl (by simp)
    have hh : {i,j} ⊆ fiber X r i := by
      intro v hm
      rcases mem_insert.mp hm with h|h
      · subst v; simp [hi,hr _ hi]
      · rw [mem_singleton.mp h]; simp [hx,hr _ hx]
    let q := redirect r j {j}
    have hq : ∀ v ∈ X, q v=if v ∈ vs then i else v := by
      intro v hx
      by_cases ht : v=j
      · subst v; simp [q,redirect,hj']
      · simp [q,redirect,hr _ hx,ht]
    refine .cons (s:=q) ⟨hf _ hx,?_,by simp,by simp [moved],?_,?_,?_⟩
      (ih (fun v hm => hl (by simp [List.mem_toFinset.mp hm]))
        (List.nodup_cons.mpr ⟨hi',hv⟩) hq)
    · rintro h
      obtain ⟨v,hv,h⟩ := mem_names.mp h
      rw [hr _ hv] at h
      split at h
      · exact he h
      · subst v; simp_all
    · simp [moved,hx,hr _ hx]
    · simpa [moved,count,he] using card_le_card hh
    · simp [q,moved]

theorem leaf_trace (hf : Route.Tally.Fit n X) (hp : X.Nonempty)
    (hn : vs.Nodup) (he : vs.toFinset=X) :
    first vs < 2^n ∧ Trace X n (only (first vs)) (leaves vs) id := by
  cases vs with
  | nil => simp [← he] at hp
  | cons i vs =>
    have hi : i ∈ X := by simp [← he]
    refine ⟨hf _ hi,synthetic hf hi (by simp [← he]) hn ?_⟩
    intro v hv
    rw [← he] at hv; simp only [List.mem_toFinset,List.mem_cons] at hv
    rcases hv with rfl|hv <;> simp_all [first,only]

namespace P
def first : Code ℝ Tower.first := (atom .head?).binary (atom .zeroI) .getD
def leaves : Code ℝ Tower.leaves :=
  (atom .tail).map ((arg.fst.seq first).pair (arg.snd.pair (arg.snd.binary (atom .nil) .cons)))
theorem leaves_time (vs : List ℕ) : leaves.time vs ≤ 80*vs.length+10 := by
  apply le_trans (map_le _ _ _ 32 ?_)
  · simp only [time_atom,WM.Machine.Op.steps,List.length_tail]; omega
  · intros; unfold first; scalar_time; omega
end P
end
end WM.Tower
