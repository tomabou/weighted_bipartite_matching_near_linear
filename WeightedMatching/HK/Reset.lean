import WeightedMatching.HK.State

/-! Only the final pass resets all cursors after augmentation. Each reset
is an explicit left-vertex scan and is charged to a successful root. -/
namespace WM.HK
open Machine

variable {W : Type}

def startLabel (us : List ℕ) (u : ℕ) : ℕ :=
  us.head?.elim 0 (fun i => if decide (i=u) then 1 else 0)

def resetOne (us : List ℕ) (s : RAM W) (u : ℕ) := node s u (startLabel us u) (row s u)
def reset (vs us : List ℕ) (s : RAM W) := vs.foldl (resetOne us) s
def restart (m : Mode) (vs us : List ℕ) (s : RAM W) :=
  if m.1 then reset vs us s else s

variable {G : Instance W} {s : RAM W} {m : Mode}
variable {M : Edges W} {u i : ℕ} {vs us fs : List ℕ}

theorem start_le (us : List ℕ) (i : ℕ) : startLabel us i ≤ 1 := by
  cases us <;> simp only [startLabel,List.head?_cons,List.head?_nil,Option.elim] <;> try split
  all_goals omega

theorem reset_eq (vs us : List ℕ) (s : RAM W) :
    (reset vs us s).2 = s.2 ∧
    (∀ i, row (reset vs us s) i = row s i) ∧
    ∀ i ∈ vs, label (reset vs us s) i = startLabel us i ∧ rest (reset vs us s) i = row s i := by
  induction vs using List.reverseRecOn with
  | nil => simp [reset]
  | append_singleton vs a ih =>
    have he : reset (vs++[a]) us s = resetOne us (reset vs us s) a := by
      simp [reset]
    rw [he]
    refine ⟨ih.1,fun _ => row_node.trans (ih.2.1 _),?_⟩
    intro i hi
    by_cases hx : i = a
    · simp [resetOne,hx,ih.2.1]
    · have hv : i ∈ vs := by simpa [hx] using hi
      simpa only [resetOne,label_node,rest_node,if_neg hx] using ih.2.2 i hv

theorem Ready.reset (hs : Stored G s M) (hr : Rows G s) (hc : m.2 = 1) (us : List ℕ) :
    Ready G (HK.reset (List.range G.l) us s) m M := by
  obtain ⟨hM,he,ha⟩ := reset_eq (List.range G.l) us s
  have hl (i : ℕ) (hi : i < G.l) := ha i (List.mem_range.mpr hi)
  refine ⟨⟨hs.valid,?_⟩,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · rw [hM]; exact hs.atRight
  · simpa only [he] using hr.present
  · intro i hi; rw [(hl i hi).2]; exact hr.all i hi
  · simpa only [he] using hr.all
  · intro i hi; rw [(hl i hi).2,he]
  · simpa only [he] using hr.sum
  · intro i hi
    rw [(hl _ hi).1,hc]
    exact start_le us i
  · intro e h
    rw [(hl _ (G.bounds _ h).1).1]
    exact (start_le us _).trans (Nat.succ_le_succ (Nat.zero_le _))
  · intro e h _
    rw [(hl _ (G.bounds _ h).1).2]
    exact hr.present _ h
  · intro _ i hi _
    rw [(hl i hi).2,he]

theorem tracking_reset (G : Instance W) (s : RAM W) (m : Mode) (M : Edges W)
    (u : ℕ) (hu : u < G.l) (us : List ℕ) :
    Walking G (reset (List.range G.l) (u::us) s) m M u [] := by
  have h := (reset_eq (List.range G.l) (u::us) s).2.2
  refine ⟨.nil _,?_,?_⟩
  · intro _
    rw [(h _ (List.mem_range.mpr hu)).1]
    simp [startLabel]
  · intro _ i hi hl _
    rw [(h _ (List.mem_range.mpr hi)).1] at hl
    simp only [startLabel,List.head?_cons,Option.elim,decide_eq_true_eq] at hl
    split at hl
    · exact Or.inl (by symm; assumption)
    · omega

theorem restart_live (hm : Allowed m) (hs : Stored G s M) (hr : Rows G s)
    (hf : Free G M (us++fs)) (hh : ∀ i ∈ fs, m.1 = false ∧ label s i = m.2)
    (hl : m.1 = false → Labels G s m) :
    Live G m (us,fs,[]) (restart m (List.range G.l) us s) M := by
  rw [restart]
  split
  · rename_i h
    refine ⟨Ready.reset hs hr (hm.finalCap h) us,hf,?_,?_⟩
    · intro i hi
      have ht := (hh _ hi).1
      simp [h] at ht
    · cases us with
      | nil => rfl
      | cons u us => exact tracking_reset _ _ _ _ u hf.first.1 us
  · rename_i hn
    refine ⟨⟨hs,hr,hl (by simpa using hn)⟩,hf,hh,?_⟩
    cases us with
    | nil => rfl
    | cons u us => exact (show Walking G s m M u [] from
        ⟨.nil _,fun h => (hn h).elim,fun h => (hn h).elim⟩)

end WM.HK
