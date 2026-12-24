import WeightedMatching.Track.Frame
namespace WM.Track
open Route.Refine Route.Cut Finset
open Route (Verts)
open Layer (Base SetE Arc)
open Save (amount countAt lit Gains Cache Shelf onList bill Edits)
open Partition (weight)
noncomputable section

abbrev Note := List ℕ × List ℕ × List ℕ
abbrev Plan := (Partition.State × Edits) × Note
def next (p : Place) (r : Owners) (t : Plan) : Place := ⟨r,Save.applyEdits p.c t.1.2⟩
def record (t : Plan) (u : Save.Response) : Result :=
  ((t.1.1,u.1),((t.2.1++u.2,t.2.2.1++Save.ids t.1.2),Save.dirty t.1.2,t.2.2.2))
def run (n : ℕ) (g : Gains) (s : Shelf) (t : Plan) :=
  record t (Save.process n g s t.1.2)
def rate (n : ℕ) := 100000*(n+1)
def score (B : Base) (n : ℕ) (p : Place) := rate n * funds B n p

structure Step (B : Base) (k n : ℕ) (a : Scene) (p : Place) (d : Scene)
    (q : Place) (z u : ℕ) (y : Result) (time : ℕ) : Prop where
  valid : Valid B k n d q y.1
  frame : Frame B n a p d q y.2
  localCost : time+300*size B y.2+500+score B n q ≤ score B n p+rate n*z
  childCost : small y.2+credit B k n d q ≤ credit B k n a p+quota k n*u

structure Prepared (B : Base) (k n : ℕ) (a : Scene) (p : Place) (d : Scene)
    (r : Owners) (z u : ℕ) (t : Plan) : Prop where
  sub : d.H ⊆ B.E
  marks : d.Z ⊆ B.X
  more : a.Z ⊆ d.Z
  gain : d.g=a.g
  rep : Partition.Rep B n d.H d.Z r d.g t.1.1
  advice : Save.Advice B k n d.H a.Z d.Z p.r r p.c t.2.1.toFinset (u+t.2.2.2.length) t.1.2
  first : onList B.X t.2.1
  second : Trie.Fits n t.2.2.1
  third : onList B.X t.2.2.2
  same : ∀ v ∈ B.X, v ∉ t.2.1 → r v=p.r v
  rows : ∀ i, i ∉ t.2.2.1 → Partition.data B n d.H d.Z r d.g i=Partition.data B n a.H a.Z p.r a.g i
  stable : ∀ i, i ∉ Save.dirty t.1.2 → ∀ v ∈ a.Z, p.r v=i → r v=i
  moved : ∀ v ∈ a.Z, v ∉ t.2.2.2 → r v=p.r v
  count : t.2.2.1.length ≤ 2
  nodup : t.2.1.Nodup
  length : t.2.2.2.length ≤ t.2.1.length
  room : 1 ≤ z + bill (weight B) t.2.1
  spend : reserve B.X r (weight B)+bill (weight B) t.2.1 ≤ reserve B.X p.r (weight B)
  charge : Save.risk B.X d.Z r+t.2.2.2.length ≤ Save.risk B.X a.Z p.r+n*u

variable {B : Base} {n k i v z u : ℕ} {a d : Scene} {p q : Place} {x : State} {r : Owners}
  {t : Plan} {X : Verts} {c : Cache} {l : Edits} {j : Save.Response}

theorem legal_fits (h : Save.Legal X n c l) : Trie.Fits n (Save.ids l) ∧
    Trie.Fits n (Save.dirty l) ∧ (Save.dirty l).length ≤ l.length := by
  induction h with
  | nil => simp [Trie.Fits,Save.ids,Save.dirty]
  | @cons c e l he _ ih =>
    have hi : e.1 < 2^n := he.1
    obtain ⟨h₁,h₂,h₃⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro v hv
      exact (List.mem_cons.mp hv).elim (fun he => he ▸ hi) (h₁ _)
    · apply fits_append _ h₂
      intro v hv; cases hh : e.2 <;> simp [Save.news,hh] at hv
      rw [hv]; exact hi
    · rw [Save.dirty,List.flatMap_cons,List.length_append,List.length_cons]
      exact (Nat.add_le_add (Save.P.news_time e).2 h₃).trans (by omega)

namespace Prepared
variable (h : Prepared B k n a p d r z u t) (hx : Valid B k n a p x)
  (hj : Save.Receipt B.X n a.g p.c x.2 t.1.2 j)
include h hj
theorem valid : Valid B k n d (next p r t) (record t j).1 := by
  refine ⟨h.rep,h.advice.valid,?_,h.sub,h.marks⟩
  rw [h.gain]; exact hj.rep
include hx in
theorem frame : Frame B n a p d (next p r t) (record t j).2 := by
  obtain ⟨h₁,h₂,_⟩ := legal_fits h.advice.legal
  refine ⟨⟨h.first.append hj.sub,fits_append h.second h₁,h₂,h.third⟩,h.more,?_,?_,?_,h.moved⟩
  · intro v hv hn
    simp only [record,List.mem_append,not_or] at hn
    have he := h.same v hv hn.1
    refine ⟨he,?_⟩
    rw [(h.valid hj).location hv,hx.location hv]
    exact congrArg₂ Save.owner (hj.same _ hv hn.2) he
  · intro i hi; simp only [record,List.mem_append,not_or] at hi
    simp only [packet,next,h.rows _ hi.1,Save.unchanged _ hi.2]; rw [h.gain]
  · intro i hi
    exact ⟨(h.advice.frame hi).1,(h.advice.frame hi).2,h.stable _ hi⟩

omit hj in
theorem child (j : Save.Response) :
    small (record t j).2+credit B k n d (next p r t) ≤ credit B k n a p+quota k n*u := by
  have hh := h.advice.spend
  have hs := Nat.mul_le_mul_left (Save.allowance k+1) h.charge
  simp only [small,record,credit,next,quota]
  ring_nf at hh hs ⊢; omega

theorem cash :
    funds B n (next p r t)+bill (weight B) j.2+6*bill (weight B) t.2.1 ≤ funds B n p := by
  have hh := hj.bill (weight B)
  have ht := h.advice.work (weight B)
  rw [← Save.bill_eq _ h.nodup] at ht
  have := h.spend
  unfold funds next; dsimp only; omega

omit hj in
theorem length_bound : size B (record t j).2 ≤
    2*bill (weight B) t.2.1 + bill (weight B) j.2+6 := by
  have hs := (legal_fits h.advice.legal).2.2
  have := h.advice.length
  have := h.count
  have := h.length
  have := Save.bill_length (Partition.positive B) t.2.1
  simp only [size,small,localSize,record,Save.bill_append,Save.ids,List.length_append,List.length_map]
  omega
end Prepared
end
end WM.Track
