import WeightedMatching.Lift.Net

/-! A level of the construction in §§4.1–4.3. The index set of the child
has room for inactive vertices. A coefficient of zero removes only the
edge. The corresponding term in the lift is still present. -/
namespace WM.Lift
open Scale Tree
noncomputable section

structure Diagram (ι V U : Type) where
  G : Net ι V
  H : Finset ι
  F : Finset ι
  nodes : Finset U
  root : U
  parent : U → U
  leaf : V → U
  cur : U → Vec V
  saved : U → Vec V
  t : Vec U
  base : Vec V
  fixed : ℝ

namespace Diagram

variable {ι V U : Type} (T : Diagram ι V U)

def a (i : U) := norm T.H T.G.w (T.G.D.B (T.cur i))
def diff (q : Vec U) : Vec U := fun i => q i - q (T.parent i)
def up (q : Vec U) : Vec V :=
  fun v => q T.root + ∑ i ∈ T.nodes, T.diff q i * T.saved i v
def down (q : Vec U) : Vec V := fun v => q (T.leaf v)
def liftPrice (q : Vec U) : Vec V := T.base + T.up q
def transpose (g : Vec V → ℝ) : Vec U → ℝ := fun q => g (T.up q)

def localDir (i : U) : Vec V := T.cur i - T.saved i
def J (i : U) := T.a i + T.t i
def tree := T.nodes.filter fun i => 0 < T.t i

def child : Net (U ⊕ ι) U where
  E := T.tree.disjSum T.F
  D := ⟨Sum.elim id (T.leaf ∘ T.G.D.tail),Sum.elim T.parent (T.leaf ∘ T.G.D.head)⟩
  w := Sum.elim T.t T.G.w
  c := Sum.elim (fun _ => 0) (T.G.res T.base)

def AtMark (T : Diagram ι V U) (v : V) :=
  ∃ e ∈ T.F, v = T.G.D.tail e ∨ v = T.G.D.head e

/-- Isolated vertices outside the finite graph need no stored price. -/
def Agree (T : Diagram ι V U) (x y : Vec V) :=
  ∀ e ∈ T.G.E, T.G.D.B x e=T.G.D.B y e

theorem Agree.gain {S : Diagram ι V U} {x y : Vec V} {g : Vec V → ℝ}
    (h : S.Agree x y) (hg : Represented S.G.D S.G.E g) : g x=g y := by
  obtain ⟨w,hw⟩ := hg
  rw [hw,hw]
  exact Finset.sum_congr rfl (fun e he => by rw [h e he])

/-- χ is the loss of (16), A the loss of (15). Current and saved
columns are indicators. Only the identities used in the lift enter
the definition, so they can be verified independently of the tree's
storage representation. -/
structure Valid (χ A : ℝ) : Prop where
  pos : T.G.pos
  disj : Disjoint T.H T.F
  cover : T.G.E = T.H.disjUnion T.F disj
  path : ∀ (q : Vec U) (v : V), T.down q v =
    q T.root + ∑ i ∈ T.nodes, T.diff q i * T.cur i v
  marks : ∀ i ∈ T.nodes, ∀ v, T.AtMark v → T.cur i v = T.saved i v
  cap : ∀ i ∈ T.nodes, norm T.H T.G.w (T.G.D.B (T.saved i)) ≤ T.t i
  tight : ∀ i ∈ T.nodes, T.t i ≤ 2 * T.a i
  extend : ∀ z, ∃ q, T.Agree (T.down q) z ∧ norm T.nodes T.a (T.diff q) ≤ χ * norm T.H T.G.w (T.G.D.B z)
  old : norm T.H T.G.w (T.G.res T.base) ≤ T.fixed
  robust : ∀ z, T.fixed ≤ A * T.G.R z
  treeLoss : 0 ≤ χ
  baseLoss : 0 ≤ A

variable {T} {χ A : ℝ}

namespace Valid
variable (h : T.Valid χ A)
include h

theorem Hsub : T.H ⊆ T.G.E := by
  rw [h.cover]
  exact fun _ he => Finset.mem_disjUnion.mpr (.inl he)

theorem Fsub : T.F ⊆ T.G.E := by
  rw [h.cover]
  exact fun _ he => Finset.mem_disjUnion.mpr (.inr he)

theorem hpos : ∀ e ∈ T.H, 0 < T.G.w e := fun _ he => h.pos _ (h.Hsub he)
theorem fpos : ∀ e ∈ T.F, 0 < T.G.w e := fun _ he => h.pos _ (h.Fsub he)

theorem nonneg : ∀ e ∈ T.H, 0 ≤ T.G.w e := fun _ he => (h.hpos _ he).le

theorem an (i : U) : 0 ≤ T.a i := norm_nonneg h.nonneg _
theorem tn : ∀ i ∈ T.nodes, 0 ≤ T.t i := fun _ hi => (norm_nonneg h.nonneg _).trans (h.cap _ hi)
theorem jn : ∀ i ∈ T.nodes, 0 ≤ T.J i := fun i hi => add_nonneg (h.an i) (h.tn _ hi)

theorem cp : T.child.pos := by
  intro e he
  cases e with
  | inl i => exact (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp he)).2
  | inr f => exact h.fpos f (Finset.inr_mem_disjSum.mp he)

theorem uniform (x : Vec ι) :
    norm T.G.E T.G.w x = norm T.H T.G.w x + norm T.F T.G.w x := by
  rw [h.cover,norm,Finset.sum_disjUnion]
  rfl

theorem hle (x : Vec ι) : norm T.H T.G.w x ≤ norm T.G.E T.G.w x :=
  Finset.sum_le_sum_of_subset_of_nonneg h.Hsub
    (fun _ he _ => mul_nonneg (h.pos _ he).le (abs_nonneg _))

theorem fle (x : Vec ι) : norm T.F T.G.w x ≤ norm T.G.E T.G.w x :=
  Finset.sum_le_sum_of_subset_of_nonneg h.Fsub
    (fun _ he _ => mul_nonneg (h.pos _ he).le (abs_nonneg _))

theorem saved_zero {i : U} (hi : i ∈ T.nodes) (ht : i ∉ T.tree) {e : ι} (he : e ∈ T.H) :
    T.G.D.B (T.saved i) e = 0 := by
  have hb : T.t i ≤ 0 := le_of_not_gt fun hpos => ht (Finset.mem_filter.mpr ⟨hi,hpos⟩)
  have hz := le_antisymm ((h.cap i hi).trans hb) (norm_nonneg h.nonneg _)
  have hs := (Finset.sum_eq_zero_iff_of_nonneg
    (fun e hm => mul_nonneg (h.nonneg e hm) (abs_nonneg (T.G.D.B (T.saved i) e)))).mp hz
  exact abs_eq_zero.mp ((mul_eq_zero.mp (hs _ he)).resolve_left (h.hpos _ he).ne')

theorem mark_up (q : Vec U) {v : V} (hv : T.AtMark v) : T.up q v = T.down q v := by
  rw [h.path,up]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [h.marks i hi v hv]

theorem mark_B (q : Vec U) {e : ι} (he : e ∈ T.F) :
    T.G.D.B (T.up q) e = T.G.D.B (T.down q) e := by
  unfold Ends.B
  rw [h.mark_up q ⟨e,he,.inl rfl⟩,h.mark_up q ⟨e,he,.inr rfl⟩]

theorem mark_local {i : U} (hi : i ∈ T.nodes) {e : ι} (he : e ∈ T.F) :
    T.G.D.B (T.localDir i) e = 0 := by
  simp only [localDir,Pi.sub_apply,Ends.B,h.marks _ hi _ ⟨e,he,.inl rfl⟩,
    h.marks _ hi _ ⟨e,he,.inr rfl⟩,sub_self]

theorem local_tv {i : U} (hi : i ∈ T.nodes) : T.G.tv (T.localDir i) ≤ T.J i := by
  rw [Net.tv,h.uniform,show norm T.F T.G.w (T.G.D.B (T.localDir i)) = 0 from
    Finset.sum_eq_zero fun _ he => by rw [h.mark_local hi he,abs_zero,mul_zero],add_zero]
  have he : T.G.D.B (T.localDir i) = fun e => T.G.D.B (T.cur i) e - T.G.D.B (T.saved i) e := by
    funext e
    simp only [Ends.B,localDir,Pi.sub_apply]
    ring
  rw [he]
  exact (norm_sub h.nonneg _ _).trans (add_le_add le_rfl (h.cap i hi))

end Valid
end Diagram
end
end WM.Lift
