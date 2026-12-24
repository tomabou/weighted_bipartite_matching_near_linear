import WeightedMatching.Atlas.Valid

/-! Relabelling child arcs by a single natural number. Child vertices
already have their final addresses. -/
namespace WM.Atlas
open Finset Scale Lift
open Layer (Arc SetE L R)
open Tree (Represented)
noncomputable section

def Keyed (E : SetE) := ∀ e ∈ E, ∀ f ∈ E, Layer.key e=Layer.key f → e=f
abbrev Child := ℕ ⊕ Arc
abbrev Picture := Diagram Arc ℕ ℕ
def identifier : Child → ℕ := Sum.elim (fun i => 2*i) (fun e => 2*Layer.key e+1)
def encode (T : Picture) (u : Child) : Arc :=
  ((identifier u,T.child.D.tail u,T.child.D.head u,T.child.c u),T.child.w u)
def listOf (T : Picture) := T.child.E.image (encode T)

variable {T : Picture} {g : Vec ℕ → ℝ} {C : ℝ} {q : Query (Vec ℕ)}
@[simp] theorem id_encode (T : Picture) (u : Child) : Layer.key (encode T u)=identifier u := rfl
@[simp] theorem L_encode (T : Picture) (u : Child) : L (encode T u)=T.child.D.tail u := rfl
@[simp] theorem R_encode (T : Picture) (u : Child) : R (encode T u)=T.child.D.head u := rfl
@[simp] theorem cost_encode (T : Picture) (u : Child) : cost (encode T u)=T.child.c u := rfl
@[simp] theorem weight_encode (T : Picture) (u : Child) : (encode T u).2=T.child.w u := rfl

theorem inj_id (h : Keyed T.F) : Set.InjOn identifier T.child.E := by
  intro u hu v hv he
  cases u with
  | inl i =>
    cases v with
    | inl j => change 2*i=2*j at he; rw [show i=j by omega]
    | inr f => change 2*i=2*Layer.key f+1 at he; omega
  | inr e =>
    cases v with
    | inl j => change 2*Layer.key e+1=2*j at he; omega
    | inr f =>
      change 2*Layer.key e+1=2*Layer.key f+1 at he
      rw [h e (inr_mem_disjSum.mp hu) f (inr_mem_disjSum.mp hv) (by omega)]
theorem injective (h : Keyed T.F) : Set.InjOn (encode T) T.child.E :=
  fun _ hu _ hv he => inj_id h hu hv (congrArg Layer.key he)
theorem keys (h : Keyed T.F) : Keyed (listOf T) := by
  intro e he f hf h'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
  rw [inj_id h hu hv h']

theorem residual_eq (T : Picture) (x : Vec ℕ) (u : Child) :
    (net (listOf T)).res x (encode T u)=T.child.res x u := rfl
theorem diff_eq (T : Picture) (x : Vec ℕ) (u : Child) :
    ends.B x (encode T u)=T.child.D.B x u := rfl
theorem cost_eq (h : Keyed T.F) (x : Vec ℕ) : (net (listOf T)).R x=T.child.R x := by
  change ∑ e ∈ listOf T, e.2*|(net (listOf T)).res x e|=_
  exact sum_image (injective h)
theorem tv_eq (h : Keyed T.F) (x : Vec ℕ) : (net (listOf T)).tv x=T.child.tv x := by
  change ∑ e ∈ listOf T, e.2*|ends.B x e|=_
  exact sum_image (injective h)

theorem lift_oracle (h : Keyed T.F) (ho : (net (listOf T)).Oracle g C q) : T.child.Oracle g C q := by
  obtain ⟨⟨hp,hq⟩,⟨hj,hb,hu,hv⟩⟩ := ho
  simp only [cost_eq h,tv_eq h] at hp hq hu hv
  exact ⟨⟨hp,hq⟩,hj,hb,hu,hv⟩

theorem represent (h : Keyed T.F) (hg : Represented T.child.D T.child.E g) :
    Represented ends (listOf T) g := by
  classical
  obtain ⟨w,hw⟩ := hg
  let f := fun e : Arc => if ht : e ∈ listOf T then w (mem_image.mp ht).choose else 0
  have he : ∀ u ∈ T.child.E, f (encode T u)=w u := by
    intro u hu
    have hh : encode T u ∈ listOf T := mem_image_of_mem _ hu
    obtain ⟨hi,hv⟩ := (mem_image.mp hh).choose_spec
    simp only [f,dif_pos hh,injective h hi hu hv]
  refine ⟨f,fun z => ?_⟩
  rw [hw,dot,dot,listOf,sum_image (injective h)]
  exact sum_congr rfl fun u hu => by rw [he _ hu,diff_eq]
end
end WM.Atlas
