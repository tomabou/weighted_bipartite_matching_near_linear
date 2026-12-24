import WeightedMatching
import BitBound.Grades

/-!
# Binary length of rational inputs

Count the binary digits in both sizes, each edge number, each endpoint,
the absolute numerator and the positive denominator, plus a sign per
edge. Separators, if used, can only increase the total input length.
-/
namespace WM.Bits
open Machine
noncomputable section

def digits (n : ℕ) := n.log2+1
def recordBits (e : Edge ℚ) :=
  digits (number e) + digits (src e) + digits (dst e) +
  digits (wt e).num.natAbs + digits (wt e).den
def inputBits (H : Instance ℚ) :=
  digits H.l + digits H.r + H.m + (H.edges.map recordBits).sum

def embedEdge (e : Edge ℚ) : Edge ℝ := (number e,src e,dst e,((wt e : ℚ) : ℝ))
def embed (H : Instance ℚ) : Instance ℝ where
  l := H.l
  r := H.r
  edges := H.edges.map embedEdge
  numbered := by rw [List.map_map]; exact H.numbered
  bounds := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact H.bounds x hx

theorem edgeCount (H : Instance ℚ) : (embed H).m ≤ inputBits H := by
  change (H.edges.map embedEdge).length ≤ _
  rw [List.length_map]
  unfold inputBits Instance.m
  omega

private theorem fitDigits {n b : ℕ} (h : digits n≤b) : n≤2^b :=
  (Nat.lt_log2_self (n:=n)).le.trans (Nat.pow_le_pow_right (by decide) h)

def common (l : Edges ℚ) := (l.map fun e => (wt e).den).prod

private theorem positive (l : Edges ℚ) : 0 < common l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons e _ ih => exact Nat.mul_pos (wt e).den_pos ih

private theorem small (l : Edges ℚ) : common l ≤ 2^(l.map recordBits).sum := by
  induction l with
  | nil => simp [common]
  | cons e t ih =>
    rw [List.map_cons,List.sum_cons,pow_add]
    exact Nat.mul_le_mul (fitDigits (n:=(wt e).den) (Nat.le_add_left _ _)) ih

private theorem multiple {e : Edge ℚ} {l : Edges ℚ} (he : e ∈ l) : (wt e).den ∣ common l := by
  induction l with
  | nil => simp at he
  | cons x xs ih =>
    change (wt e).den ∣ (wt x).den * common xs
    rcases List.mem_cons.mp he with rfl|h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

private theorem initial_size (H : Instance ℚ) (i : ℕ) : inputBits H ≤ size (inputBits H) i := by
  refine le_trans ?_ (size.mono (t:=inputBits H) (i:=0) le_rfl (Nat.zero_le i))
  rw [size,pow_one]
  omega

def initial (H : Instance ℚ) : Window where
  t := inputBits H
  d _ := common H.edges
  pos _ := positive _
  nested _ := dvd_refl _
  small i := (small H.edges).trans (Nat.pow_le_pow_right (by decide)
    ((Nat.le_add_left _ _).trans (initial_size H i)))

private theorem field_bound {H : Instance ℚ} {n : ℕ} (h : digits n ≤ inputBits H) :
    ok (initial H) Grade.bot n :=
  (fits_nat _).mpr (fitDigits (h.trans (initial_size H 0)))

private theorem weight_bound {H : Instance ℚ} {e : Edge ℚ} (he : e ∈ H.edges)
    (hn : digits (wt e).num.natAbs ≤ inputBits H) :
    ok (initial H) Grade.bot ((wt e : ℚ):ℝ) := by
  let q := wt e
  have hd : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have heq : (q:ℝ) * q.den = q.num := by
    rw [Rat.cast_def,div_mul_cancel₀ _ (by linarith)]
  change Fits (initial H) 0 q
  refine ⟨?_,Grid.change ⟨q.num,heq⟩ (multiple he)⟩
  have hn' := fitDigits (hn.trans (initial_size H 0))
  have hu : (q.num.natAbs:ℝ) ≤ 2 ^ size (inputBits H) 0 := by exact_mod_cast hn'
  rw [Int.cast_natAbs,Int.cast_abs,← heq,abs_mul,abs_of_nonneg (a:=(q.den:ℝ)) (Nat.cast_nonneg _)] at hu
  exact (le_mul_of_one_le_right (abs_nonneg _) hd).trans hu

theorem input_ok (H : Instance ℚ) : ok (initial H) Grade.bot (embed H).input := by
  change (ok (initial H) Grade.bot H.l ∧ ok (initial H) Grade.bot H.r) ∧
    ∀ e ∈ H.edges.map embedEdge, ok (initial H) Grade.bot e
  refine ⟨⟨field_bound (by unfold inputBits; omega),field_bound (by unfold inputBits; omega)⟩,?_⟩
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  have h : recordBits e ≤ inputBits H :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f:=recordBits) he)).trans (Nat.le_add_left _ _)
  unfold recordBits at h
  exact ⟨field_bound (n:=number e) (by omega),field_bound (n:=src e) (by omega),
    field_bound (n:=dst e) (by omega),weight_bound he (by omega)⟩

/-- A particular initial memory for measuring lengths. Results and
execution times are proved equal for all initial memories. -/
def blank : Work :=
  let e : Edge ℝ := (0,0,0,0)
  (fun _ => none,fun _ => e,fun _ => e,(),fun _ => (0,[],[]),fun _ => none)

theorem blank_ok (w : Window) : ok w Grade.bot blank := by
  have z : ok w Grade.bot (0 : ℕ) := (fits_nat 0).mpr (Nat.zero_le _)
  have h : ok w Grade.bot ((0,0,0,0) : Edge ℝ) := ⟨z,z,z,Fits.zero w 0⟩
  have l : ok w Grade.bot ([] : Edges ℝ) := fun _ he => False.elim (List.not_mem_nil he)
  exact ⟨fun _ => trivial,fun _ => h,fun _ => h,trivial,fun _ => ⟨z,l,l⟩,fun _ => trivial⟩

end
end WM.Bits
