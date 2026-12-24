import WeightedMatching.Oracle.Bottom
namespace WM.Oracle
open Scale Finset Lift
open Layer (Arc SetE L R)
open Atlas (net)
open Save (Gains)
open Tree.K (solve build assess keys)
noncomputable section

abbrev Datum := ℕ × ℝ × ℝ
abbrev Data := List Datum
abbrev Leaf := Answer × Data
def datum (o : Output) (e : Arc) : Datum :=
  (Layer.key e,Atlas.cost e-Tree.K.dropAt o.1 e,Tree.K.dropAt o.2.2.1 e)
def leaf (n : ℕ) (g : Gains) (l : Arcs) : Leaf :=
  let o := bottom n g l
  (report o,l.map (datum o))
def data (q : Q) (e : Arc) : Datum :=
  (Layer.key e,Atlas.cost e-Atlas.ends.B q.p e,Atlas.ends.B q.d e)

variable {l : Arcs} {E : SetE} {n k m : ℕ} {vs : List ℕ} {g : Gains} {e : Arc}
theorem lengths (I : Tree.KernelIn ℝ) :
    (solve I).1.length=2*I.1.length+I.2.length ∧
    (solve I).2.2.1.length≤2*I.1.length+I.2.length := by
  have hwin (l : List Tree.Choice) (a : Tree.Choice) (n : ℕ) (ha : a.1.length≤n)
      (hl : ∀ b ∈ l, b.1.length≤n) : (l.foldl Tree.K.better a).1.length≤n := by
    induction l generalizing a with
    | nil => exact ha
    | cons b l ih =>
      rw [List.foldl_cons]; apply ih
      · have := hl _ List.mem_cons_self; rw [Tree.K.better]; split
        · exact ha
        · split <;> assumption
      · exact fun _ hm => hl _ (List.mem_cons_of_mem _ hm)
  let J : Tree.KernelIn ℝ := (Tree.K.sort I.1,I.2)
  have hv : (keys J).length=2*I.1.length+I.2.length := by
    rw [Tree.keys_length]; simp [J,Tree.K.sort]
  change (build J.1 (keys J) none).length=_ ∧ (Tree.K.directions J (keys J)).1.length≤_
  refine ⟨(Tree.build_length ..).trans hv, hwin _ _ _ (Nat.zero_le _) ?_⟩
  intro a ha; obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
  rw [assess,Tree.K.orient]; split <;> simp [Tree.K.negate,hv]

theorem output_length (h : Atlas.Regular n k E) (hl : Lists E l) (g : Gains) :
    let o := bottom n g l
    o.1.length ≤ 4*l.length+1 ∧ o.2.2.1.length ≤ 4*l.length+1 := by
  have hs := (scope h hl).bound
  rw [← hl.length] at hs
  have ht := lengths (l,charges n g (sites n l))
  simp only [charges,List.length_map] at ht; simp only [bottom,charges]; omega

theorem leaf_correct (h : Atlas.Regular n k E) (hl : Lists E l) (hg : Asked E n g)
    (hm : E.card≤m) :
    ∃ q, Reply E n g m q (leaf n g l).1 ∧ (leaf n g l).1.2.2.2=none ∧
      (leaf n g l).2=l.map (data q) :=
  ⟨Net.bottom (bottom n g l),bottom_correct h hl hg hm,rfl,rfl⟩
end
end WM.Oracle
