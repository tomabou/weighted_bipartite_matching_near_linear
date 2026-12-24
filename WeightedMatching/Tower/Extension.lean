import WeightedMatching.Tower.Paths

/-! Lemma B, including the artificial root. Extension is existential,
so none of the choices in this file are primitives of the code. -/
namespace WM.Tower
open Layer Route.Refine Route.Cut Finset
open Route (Verts)
open Scale (Vec)
open Route.Patch (only)
noncomputable section

def loss (a : Route.Block.Setup) : ℕ → ℕ
  | 0 => 0
  | h+1 => deficit a+loss a h * factor a

def Extends (B : Base) (H : SetE) (rs : Profile) (χ : ℕ) :=
  ∀ z : Vec ℕ, ∃ p : Price, p 0=z ∧ p rs.length=0 ∧
    variation B.X H rs p ≤ (χ:ℝ)*∑ e ∈ H, e.2*|z (L e)-z (R e)|

variable {G : Model} {H : SetE} {N h d v i : ℕ} {r : Owners}
  {x : Stack} {t : State} {rs : Profile}

theorem Held.extend (a : Held N H G h r d x rs v) (hs : H ⊆ G.E) (z : Vec ℕ) :
    ∃ p : Price, p 0=z ∧ p (r::rs).length=0 ∧
      variation G.X H (r::rs) p ≤ (loss G.a h:ℝ)*error H r z := by
  induction a generalizing z with
  | top _ he =>
    exact ⟨prepend z 0,rfl,rfl,by simp [variation_top hs he,loss]⟩
  | @push G J h r u d x xs rs v hb hn hc _ _ ih =>
    obtain ⟨y,hu,he⟩ := extend_one (Account.rep hc) hs z
    obtain ⟨p,hp,hz,ht⟩ := ih (by rw [hn.base]; exact hs) y
    rw [hn.base,hn.setup] at ht
    refine ⟨prepend z p,rfl,hz,?_⟩
    rw [variation_cons,hp,loss,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]
    exact add_le_add hu (ht.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))

theorem extension (a : Valid G N h H t rs v) :
    (id::rs : Profile).length=h+1 ∧ Nested G.X (id::rs) ∧
    Extends G.toBase H (id::rs) (loss G.a h) := by
  obtain ⟨ht,d,ha,_⟩ := a
  refine ⟨by rw [List.length_cons,ha.length],ha.nested,fun z => ?_⟩
  simpa only [error_eq,id_eq] using ha.extend ht.sub z

end
end WM.Tower
