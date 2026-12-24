import WeightedMatching.Save.Delete
namespace WM.Save
open Route.Refine Route.Cut Finset
open Route (Verts)
open Layer (Base SetE)
noncomputable section

def renew (B : Base) (H : SetE) (Z : Verts) (r : Owners) (i j : ℕ) : Edits :=
  [reset i (clean B H Z r i).2,reset j (clean B H Z r j).2]
structure Outside (B : Base) (k : ℕ) (H : SetE) (Z Y : Verts) (r q : Owners)
    (c : Cache) (i j : ℕ) : Prop where
  fit : ∀ v, v≠i → v≠j → Fits B k H Y q v (c v)
  tight : ∀ v, v≠i → v≠j → Tight B H q v (c v)
  same : ∀ v, v≠i → v≠j → (lit Z r v ↔ lit Y q v)

variable {B : Base} {H F : SetE} {Z Y S : Verts} {k n N i j v p : ℕ} {r q : Owners}
  {a : Slot} {c : Cache}

theorem renew_other (hv : v ≠ i) (hj : v ≠ j) (c : Cache) (B : Base) (H : SetE)
    (Z : Verts) (r : Owners) :
    applyEdits c (renew B H Z r i j) v=c v :=
  unchanged c (by simp [ids,renew,reset,hv,hj])

theorem renew_eq (hv : v=i ∨ v=j) (c : Cache) (B : Base) (H : SetE)
    (Z : Verts) (r : Owners) :
    applyEdits c (renew B H Z r i j) v=clean B H Z r v := by
  by_cases ht : v=j
  · subst v; simp [renew,clean]
  have := hv.resolve_right ht
  subst v; simp [renew,Function.update_of_ne ht,clean]

theorem renew_sub (c : Cache) (B : Base) (H : SetE) (Z : Verts) (r : Owners) (i j v : ℕ) :
    (applyEdits c (renew B H Z r i j) v).1 ⊆ (c v).1 := by
  by_cases ht : v=i ∨ v=j
  · rw [renew_eq ht]; exact empty_subset _
  rw [renew_other (not_or.mp ht).1 (not_or.mp ht).2]

theorem two (b : Ruler.Limits B n k N) (hs : H ⊆ B.E)
    (hd : ∀ i j, i≠j → Disjoint (c i).1 (c j).1)
    (hi : i < 2^n) (hj : j < 2^n) (hp : 0 < p) (ho : Outside B k H Z Y r q c i j) :
    Advice B k n H Z Y r q c S p (renew B H Y q i j) := by
  let d := applyEdits c (renew B H Y q i j)
  have row : ∀ v, Fits B k H Y q v (d v) ∧ Tight B H q v (d v) := by
    intro v; unfold d
    by_cases ht : v=i ∨ v=j
    · rw [renew_eq ht]; exact clean_ok b hs _ _ _
    obtain ⟨ha,hb⟩ := not_or.mp ht
    rw [renew_other ha hb]; exact ⟨ho.fit _ ha hb,ho.tight _ ha hb⟩
  refine ⟨.cons ⟨hi,trivial⟩ (legal_reset hj _ _),⟨⟨fun v => (row v).1,?_⟩,fun v => (row v).2⟩,
    le_rfl,?_,?_,?_⟩
  · exact fun v u he => (hd _ _ he).mono (renew_sub ..) (renew_sub ..)
  · intro m; simp [work,renew,reset]
  · have ha := stamp_change k hi c (clean B H Y q i)
    have hb := stamp_change k hj (Function.update c i (clean B H Y q i)) (clean B H Y q j)
    change stamp k n (Function.update (Function.update c i (clean B H Y q i)) j (clean B H Y q j))+2 ≤ _
    have := Nat.le_mul_of_pos_right (allowance k) hp
    unfold allowance at *; omega
  · intro v hv; change v ∉ [i,j] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hv
    exact ho.same _ hv.1 hv.2

theorem skip (h : Valid B k H Y q c) (he : ∀ i, lit Z r i ↔ lit Y q i) :
    Advice B k n H Z Y r q c S p [] :=
  ⟨.nil _,h,by simp,fun _ => Nat.zero_le _,by simp [dirty],fun i _ => he i⟩
end
end WM.Save
