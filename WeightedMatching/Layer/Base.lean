import WeightedMatching.Layer.Digits
/-! The fixed input edge set, a live subset, and the unit
multiplicities of one quotient. All names and copy numbers are
ordinary polynomially bounded indices. -/
namespace WM.Layer
open Finset Route.Refine Route.Cut
open Route (Verts)
open Route.Block (Setup)
noncomputable section
abbrev Arc := Tree.Arc ℝ
abbrev SetE := Finset Arc
def key (e : Arc) := number e.1
def L (e : Arc) := src e.1
def R (e : Arc) := dst e.1
def active (H : SetE) (r : Owners) := H.filter fun e => r (L e) ≠ r (R e)
def inward (H : SetE) (r : Owners) (V : Verts) :=
  (active H r).filter fun e => r (L e) ∈ V ∧ r (R e) ∈ V
def hits (r : Owners) (e : Arc) (v : ℕ) :=
  (if r (L e)=v then 1 else 0)+(if r (R e)=v then 1 else 0)
def mass (H : SetE) (p : Arc → ℕ) := ∑ e ∈ H, p e
def degree (H : SetE) (p : Arc → ℕ) (r : Owners) : Mass :=
  fun v => ∑ e ∈ H, p e*hits r e v
def ones : Arc → ℕ := fun _ => 1
def touch (H : SetE) (S : Verts) := H.filter fun e => L e ∈ S ∨ R e ∈ S

structure Base where
  X : Verts
  E : SetE
  ends : ∀ e ∈ E, L e ∈ X ∧ R e ∈ X
  keys : ∀ e ∈ E, ∀ f ∈ E, key e=key f → e=f
  pos : ∀ e ∈ E, 0 < e.2

structure Model extends Base where
  a : Setup
  k : ℕ
  τ : ℝ
  enough : a.d ≤ a.n
  length : k+k ≤ a.n
  fit : ∀ e ∈ E, key e < 2^k
  scale : 0 < τ
  upper : ∀ e ∈ E, e.2/τ < 2^k
  size : X.card < 2^a.n
namespace Model
def copies (G : Model) : Arc → ℕ := fun e => floor G.k (e.2/G.τ)
def unit (G : Model) (r : Owners) (e : Arc) (j : ℕ) : Route.Edge :=
  (key e*2^G.k+j,r (L e),r (R e))
def units (G : Model) (r : Owners) (H : SetE) : Route.Edges :=
  H.biUnion fun e => (range (G.copies e)).image (G.unit r e)
def weight (G : Model) : Mass := fun v => 1 + degree G.E ones id v
def pad (G : Model) (r : Owners) : Mass :=
  fun v => G.a.θ*volume G.weight (fiber G.X r v)
def world (G : Model) (r : Owners) (H : SetE) : Route.Block.World :=
  ⟨G.X,r,G.units r (active H r),G.pad r⟩
end Model
variable {G : Model} {H F : SetE} {r q : Owners} {S V : Verts} {e f : Arc} {v j i : ℕ}
  {b : Route.Edge} {p : Arc → ℕ}

@[simp] theorem mem_active : e ∈ active H r ↔ e ∈ H ∧ r (L e) ≠ r (R e) := mem_filter
@[simp] theorem mem_inward : e ∈ inward H r V ↔ e ∈ active H r ∧ r (L e) ∈ V ∧ r (R e) ∈ V := mem_filter
@[simp] theorem mem_touch : e ∈ touch H S ↔ e ∈ H ∧ (L e ∈ S ∨ R e ∈ S) := mem_filter
theorem active_sub (H : SetE) (r : Owners) : active H r ⊆ H := filter_subset _ _
theorem inward_sub (H : SetE) (r : Owners) (V : Verts) : inward H r V ⊆ H :=
  (filter_subset ..).trans (active_sub ..)
theorem touch_sub (H : SetE) (S : Verts) : touch H S ⊆ H := filter_subset _ _
theorem active_eq {B : Base} (h : H ⊆ B.E) (he : ∀ v ∈ B.X, q v=r v) : active H q=active H r := by
  refine filter_congr fun e hm => ?_
  rw [he _ (B.ends _ (h hm)).1,he _ (B.ends _ (h hm)).2]
theorem mass_mono (p : Arc → ℕ) (h : F ⊆ H) : mass F p ≤ mass H p :=
  sum_le_sum_of_subset h
theorem mass_union (p : Arc → ℕ) (h : Disjoint F H) : mass (F ∪ H) p=mass F p+mass H p :=
  sum_union h

namespace Model
theorem copies_lt (G : Model) (e : Arc) : G.copies e < 2^G.k := floor_lt _ _
theorem copies_le (he : e ∈ G.E) : G.copies e*G.τ ≤ e.2 :=
  (le_div_iff₀ G.scale).mp (floor_le G.k (div_nonneg (G.pos _ he).le G.scale.le))
theorem enough_copies (he : e ∈ G.E) : e.2 < ((G.copies e:ℝ)+1)*G.τ :=
  (div_lt_iff₀ G.scale).mp (le_floor (G.upper _ he))
@[simp] theorem mem_units : b ∈ G.units r H ↔ ∃ e ∈ H, ∃ j < G.copies e, G.unit r e j=b := by
  simp [units]
theorem unique (he : e ∈ G.E) (hf : f ∈ G.E) (hi : i < G.copies e) (hj : j < G.copies f)
    (h : (G.unit r e i).1=(G.unit q f j).1) : e=f ∧ i=j := by
  obtain ⟨h₁,h₂⟩ := Pricing.pair_inj (hi.trans (G.copies_lt _)) (hj.trans (G.copies_lt _)) h
  exact ⟨G.keys e he f hf h₁,h₂⟩
theorem unit_fit (h : H ⊆ G.E) (r : Owners) : Route.Journal.Fit G.a.n (G.units r H) := by
  constructor
  · intro b hb
    obtain ⟨e,he,i,hi,rfl⟩ := mem_units.mp hb
    exact (Pricing.pair_lt (G.fit _ (h he)) (hi.trans (G.copies_lt _))).trans_le
      (Nat.pow_le_pow_right (by decide) G.length)
  · intro b hb c hc hu
    obtain ⟨e,he,i,hi,rfl⟩ := mem_units.mp hb
    obtain ⟨f,hf,j,hj,rfl⟩ := mem_units.mp hc
    obtain ⟨rfl,rfl⟩ := unique (h he) (h hf) hi hj hu
    rfl
end Model
end
end WM.Layer
