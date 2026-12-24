import WeightedMatching.Route.Flow

/-! Counting boundary edges in a numbered multigraph. Parallel
channels have distinct identifiers. Loops have zero boundary cost. -/
namespace WM.Route.Cut
open Route Finset
abbrev Mass := ℕ → ℕ
def volume (m : Mass) (U : Verts) := ∑ v ∈ U, m v
def Closed (V : Verts) (E : Edges) := ∀ e ∈ E, e.2.1 ∈ V ∧ e.2.2 ∈ V
def induced (E : Edges) (S : Verts) := E.filter fun e => e.2.1 ∈ S ∧ e.2.2 ∈ S
def across (S : Verts) (e : Edge) := decide (e.2.1 ∈ S) != decide (e.2.2 ∈ S)
def border (E : Edges) (S : Verts) := E.filter (fun e => across S e)
def cut (E : Edges) (S : Verts) := (border E S).card
def degree (E : Edges) (v : ℕ) :=
  (E.filter fun e => e.2.1 = v).card + (E.filter fun e => e.2.2 = v).card
def Degrees (V : Verts) (E : Edges) (m : Mass) (D : ℕ) :=
  ∀ v ∈ V, degree E v ≤ D*m v
def Sparse (E : Edges) (m : Mass) (b : ℕ) (S : Verts) := b*cut E S ≤ volume m S
def Expands (V : Verts) (E : Edges) (m : Mass) (b : ℕ) :=
  ∀ S ⊆ V, min (volume m S) (volume m (V \ S)) ≤ b*cut E S
def unit : Mass := fun _ => 1
def flag (A : Verts) (v : ℕ) : ℕ := if v ∈ A then 1 else 0
def indic (A : Verts) (v : ℕ) : ℤ := if v ∈ A then 1 else 0

variable {V U W S A B : Verts} {E F : Edges} {m : Mass} {D : ℕ}

@[simp] theorem volume_unit (A : Verts) : volume unit A = A.card := by simp [volume,unit]

theorem volume_mono (m : Mass) (h : S ⊆ V) : volume m S ≤ volume m V :=
  Finset.sum_le_sum_of_subset h

theorem volume_sub (m : Mass) (h : S ⊆ V) :
    volume m (V \ S)+volume m S = volume m V := Finset.sum_sdiff h

theorem volume_disjoint (m : Mass) (ha : A ⊆ V) (hb : B ⊆ V) (h : Disjoint A B) :
    volume m A + volume m B ≤ volume m V := by
  rw [volume,volume,← sum_union h]
  exact volume_mono _ (union_subset ha hb)

theorem volume_pos (hm : ∀ v ∈ V, 0 < m v) (ha : A ⊆ V) (h : A.Nonempty) :
    0 < volume m A := by
  obtain ⟨v,hv⟩ := h
  exact (hm _ (ha hv)).trans_le (Finset.single_le_sum (f := m) (by intros; omega) hv)

theorem cut_eq (E : Edges) (A : Verts) :
    cut E A = ∑ e ∈ E, if across A e then 1 else 0 := card_filter _ _

theorem cut_compl (h : Closed V E) (A : Verts) : cut E (V \ A) = cut E A := by
  rw [cut_eq,cut_eq]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨hx,hy⟩ := h e he
  by_cases h₁ : e.2.1 ∈ A <;> by_cases h₂ : e.2.2 ∈ A <;> simp [across,h₁,h₂,hx,hy]

theorem cut_add (h : Closed V E) (A B : Verts) :
    cut E (A ∪ B) ≤ cut E A + cut (induced E (V \ A)) B := by
  rw [cut_eq,cut_eq,cut_eq,induced,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro e he
  obtain ⟨hx,hy⟩ := h e he
  by_cases h₁ : e.2.1 ∈ A <;> by_cases h₂ : e.2.2 ∈ A <;> simp [across,h₁,h₂,hx,hy]
  all_goals split <;> omega

theorem cut_drop (E F : Edges) (A : Verts) :
    cut E A ≤ F.card + cut (E \ F) A := by
  have he : border E A ⊆ F ∪ border (E \ F) A := by
    intro e h
    obtain ⟨he,hc⟩ := mem_filter.mp h
    by_cases hf : e ∈ F
    · exact mem_union_left _ hf
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,hf⟩,hc⟩)
  exact (card_le_card he).trans (card_union_le _ _)

theorem induced_closed (E : Edges) (S : Verts) : Closed S (induced E S) :=
  fun _ he => (mem_filter.mp he).2

theorem induced_sub (E : Edges) (S : Verts) : induced E S ⊆ E := filter_subset _ _

theorem degree_mono (h : E ⊆ F) (v : ℕ) : degree E v ≤ degree F v :=
  Nat.add_le_add (card_le_card (filter_subset_filter _ h)) (card_le_card (filter_subset_filter _ h))

theorem Degrees.sub (hd : Degrees V E m D) (hv : U ⊆ V) (he : F ⊆ E) :
    Degrees U F m D := fun v h => (degree_mono he v).trans (hd v (hv h))

theorem flag_sum (E : Edges) (f : Edge → ℕ) (A : Verts) :
    (∑ e ∈ E, flag A (f e)) = ∑ v ∈ A, (E.filter fun e => f e = v).card := by
  have hh : ∀ i, flag A i = ∑ v ∈ A, if i = v then 1 else 0 := by
    intro i; simp [flag]
  simp only [hh,card_filter]
  rw [sum_comm]

theorem degree_sum (E : Edges) (A : Verts) :
    (∑ e ∈ E, (flag A e.2.1 + flag A e.2.2)) = volume (degree E) A := by
  rw [sum_add_distrib,flag_sum E (fun e => e.2.1),flag_sum E (fun e => e.2.2),
    ← sum_add_distrib]
  rfl

theorem Degrees.total (hd : Degrees V E m D) (ha : A ⊆ V) :
    volume (degree E) A ≤ D*volume m A := by
  unfold volume
  rw [mul_sum]
  exact sum_le_sum fun _ hv => hd _ (ha hv)

end WM.Route.Cut
