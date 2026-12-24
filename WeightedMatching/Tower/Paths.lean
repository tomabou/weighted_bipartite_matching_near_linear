import WeightedMatching.Tower.Propagate
namespace WM.Tower
open Layer Route.Refine Route.Cut Finset
open Route (Verts)
open Scale (Vec)
open Route.Patch (only)
noncomputable section

def level (rs : Profile) (i : ℕ) : Owners := (rs[i]?).getD (only 0)
def point (X : Verts) (r : Owners) (v : ℕ) :=
  if h : v ∈ names X r then Classical.choose (mem_names.mp h) else 0
def parent (X : Verts) (rs : Profile) (i : ℕ) : Owners :=
  level rs (i+1) ∘ point X (level rs i)
def Nested (X : Verts) (rs : Profile) :=
  ∀ i v, v ∈ X → parent X rs i (level rs i v) = level rs (i+1) v
abbrev Price := ℕ → Vec ℕ
def rowCost (X : Verts) (H : SetE) (rs : Profile) (p : Price) (i : ℕ) :=
  cost X H (level rs i) (parent X rs i) (p i) (p (i+1))
def variation (X : Verts) (H : SetE) (rs : Profile) (p : Price) :=
  ∑ i ∈ range rs.length, rowCost X H rs p i
def prepend (z : Vec ℕ) (p : Price) : Price
  | 0 => z
  | i+1 => p i

variable {G : Model} {H : SetE} {X : Verts} {N h d v i : ℕ} {q r s : Owners}
  {x : Stack} {rs : Profile} {p : Price}

@[simp] theorem level_zero (r : Owners) (rs : Profile) : level (r::rs) 0=r := rfl
@[simp] theorem level_next (r : Owners) (rs : Profile) (i : ℕ) :
    level (r::rs) (i+1)=level rs i := rfl
@[simp] theorem level_last (rs : Profile) : level rs rs.length=only 0 := by simp [level]
@[simp] theorem parent_next (X : Verts) (r : Owners) (rs : Profile) (i : ℕ) :
    parent X (r::rs) (i+1)=parent X rs i := rfl
@[simp] theorem first_value (z : Vec ℕ) (p : Price) : prepend z p 0=z := rfl
@[simp] theorem next_value (z : Vec ℕ) (p : Price) (i : ℕ) : prepend z p (i+1)=p i := rfl

theorem point_mem (hi : i ∈ names X r) : point X r i ∈ fiber X r i := by
  rw [point,dif_pos hi]; exact mem_fiber.mpr (Classical.choose_spec (mem_names.mp hi))
theorem parent_head (hi : i ∈ names X r) (s : Owners) (rs : Profile) :
    parent X (r::(s ∘ r)::rs) 0 i=s i := by
  change s (r (point X r i))=_
  rw [(mem_fiber.mp (point_mem hi)).2]

theorem nested_top (X : Verts) (r : Owners) : Nested X [r] := by
  intro i v _
  rfl
theorem nested_cons (hn : Nested X ((s ∘ r)::rs)) : Nested X (r::(s ∘ r)::rs) := by
  rintro (_|i) v hv
  · exact parent_head (name r hv) s rs
  · exact hn i v hv

theorem variation_cons (X : Verts) (H : SetE) (r s : Owners) (rs : Profile) (z : Vec ℕ) (p : Price) :
    variation X H (r::(s ∘ r)::rs) (prepend z p)=
      cost X H r s z (p 0)+variation X H ((s ∘ r)::rs) p := by
  rw [variation,List.length_cons,sum_range_succ',add_comm]
  refine congrArg (· + variation X H ((s ∘ r)::rs) p) ?_
  simp only [rowCost,level_zero,cost,first_value,next_value]
  refine sum_congr rfl fun i hi => ?_
  rw [gap,gap,parent_head hi]

theorem variation_top (hs : H ⊆ G.E) (ha : active H r=∅) (p : Price) :
    variation G.X H [r] p=0 := by
  apply sum_eq_zero
  intro i hi
  have hz : i=0 := by simpa using hi
  subst i; rw [rowCost,level_zero,cost]
  apply sum_eq_zero
  intro v _
  rw [← weight_eq hs,weight,ha]; simp [load]

theorem Held.nested (a : Held N H G h r d x rs v) : Nested G.X (r::rs) := by
  induction a with
  | top => exact nested_top _ _
  | push _ hn _ _ _ ih => rw [hn.base] at ih; exact nested_cons ih

end
end WM.Tower
