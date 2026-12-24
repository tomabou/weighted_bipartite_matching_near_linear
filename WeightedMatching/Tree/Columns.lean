import WeightedMatching.Tree.Join

/-!
A unit edge cost produces a cut column. On every connected component
the column has diameter at most one. Only the component containing
that edge can have nonzero diameter.
-/
namespace WM.Tree
open Scale
noncomputable section
variable {ι V : Type} [DecidableEq ι] [DecidableEq V]
variable {D : Ends ι V} {l : List ι} {e f : ι} {w : Vec ι}

def unit (e : ι) : Vec ι := fun f => if e = f then 1 else 0
def column (D : Ends ι V) (l : List ι) (f : ι) : Vec V := interpolate D l (unit f)
def entry (D : Ends ι V) (l : List ι) (e f : ι) := D.B (column D l f) e

theorem unseen (h : f ∉ l) : column D l f = fun _ => 0 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    simp only [List.mem_append, List.mem_singleton, not_or] at h
    unfold column at *
    rw [interpolate_snoc, ih h.1]
    funext x
    simp [unit, h.2,align]

def Localized (a : V → V) (p : Vec V) (z : V) : Prop :=
  ∀ i j, a i = a j → |p i - p j| ≤ 1 ∧ (a i ≠ a z → p i = p j)

omit [DecidableEq ι] in
theorem localize_join {a : V → V} {p : Vec V} {z : V} (h : Localized a p z) (u v : V) :
    Localized (join a u v) (align a p u v 0) z := by
  have cross : ∀ i j, a i = a u → a j = a v → a u ≠ a v →
      |align a p u v 0 i - align a p u v 0 j| ≤ 1 ∧
      (join a u v i ≠ join a u v z → align a p u v 0 i = align a p u v 0 j) := by
    intro i j hi hj hn
    have hju : a j ≠ a u := fun he => hn (he.symm.trans hj)
    obtain ⟨bi,ci⟩ := h i u hi
    obtain ⟨bj,cj⟩ := h j v hj
    simp only [align, if_pos (And.intro hi hn), if_neg (not_and_of_not_left _ hju)]
    constructor
    · by_cases he : a i = a z
      · have hne : a j ≠ a z := fun he' => hju (he'.trans (he.symm.trans hi))
        rw [cj hne, show p i + (0 - (p u - p v)) - p v = p i - p u by ring]
        exact bi
      · rw [ci he, show p u + (0 - (p u - p v)) - p j = p v - p j by ring,abs_sub_comm]
        exact bj
    · intro ne
      have eq : join a u v i = join a u v j :=
        (join_old hi u v).trans ((join_equal _ _ _).trans (join_old hj u v).symm)
      have ai : a i ≠ a z := fun h => ne (join_old h u v)
      have aj : a j ≠ a z := fun h => ne (eq.trans (join_old h u v))
      rw [ci ai, cj aj]
      ring
  intro i j hij
  by_cases he : a i = a j
  · obtain ⟨hb,hc⟩ := h i j he
    refine ⟨by rwa [align_old he],fun hn => ?_⟩
    rw [← sub_eq_zero, align_old he, hc (fun he' => hn (join_old he' _ _)), sub_self]
  by_cases hi : a i = a u
  · have hj : a j ≠ a u := fun hj => he (hi.trans hj.symm)
    have hev : a j = a v := by simpa [join,hi,hj] using hij.symm
    exact cross _ _ hi hev (fun h => hj (hev.trans h.symm))
  · have hj : a j = a u := by
      by_contra hj
      exact he (by simpa [join,hi,hj] using hij)
    have hev : a i = a v := by simpa [join,hi,hj] using hij
    obtain ⟨hb,hc⟩ := cross _ _ hj hev (fun h => hi (hev.trans h.symm))
    rw [abs_sub_comm]
    exact ⟨hb, fun hn => (hc (fun h => hn (hij.trans h))).symm⟩

omit [DecidableEq ι] in
theorem localize_unit (a : V → V) (u v : V) :
    Localized (join a u v) (align a (fun _ => 0) u v 1) u := by
  intro i j hij
  have h (i : V) : join a u v i ≠ join a u v u → a i ≠ a u :=
    fun hn he => hn (join_old he u v)
  constructor
  · simp only [align]
    split_ifs <;> norm_num
  · intro hn
    have hn' : join a u v j ≠ join a u v u := fun he => hn (hij.trans he)
    simp [align,h i hn,h j hn']

theorem localized (D : Ends ι V) (f : ι) (hn : l.Nodup) :
    Localized (labels D l) (column D l f) (D.tail f) := by
  induction l using List.reverseRecOn with
  | nil => intro i j _; simp [column]
  | append_singleton l e ih =>
    obtain ⟨h1,_,h3⟩ := List.nodup_append.mp hn
    unfold column
    rw [labels_snoc,interpolate_snoc]
    by_cases he : f = e
    · subst e
      have hne : f ∉ l := fun hf => h3 _ hf f List.mem_cons_self rfl
      have hu := unseen (D:=D) hne
      unfold column at hu
      rw [hu,show unit f f = 1 by simp [unit]]
      exact localize_unit _ _ _
    · rw [show unit f e = 0 by simp [unit,he]]
      exact localize_join (ih h1) _ _

theorem entry_abs (D : Ends ι V) (hn : l.Nodup) (he : e ∈ l) (f : ι) :
    |entry D l e f| ≤ 1 :=
  ((localized D f hn) _ _ (labels_connected he)).1

theorem entry_prefix (D : Ends ι V) (s t : List ι) (e f : ι) :
    entry D (s ++ e :: t) e f = entry D (s ++ [e]) e f := by
  have hp := preserve (D := D) (unit f) (show e ∈ s ++ [e] by simp) t
  simpa only [List.append_assoc, List.singleton_append] using hp

theorem diagonal (D : Ends ι V) (hn : l.Nodup) (he : e ∈ l) :
    entry D l e e = 0 ∨ entry D l e e = 1 := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem he
  have hne : e ∉ s := fun he => (List.nodup_append.mp hn).2.2 _ he _ List.mem_cons_self rfl
  rw [entry_prefix]
  have h := unseen (D:=D) hne
  unfold entry column
  unfold column at h
  rw [interpolate_snoc,h]
  by_cases hz : labels D s (D.tail e) = labels D s (D.head e)
  · left
    simp [Ends.B, align, hz]
  · right
    simp [Ends.B, align, hz, Ne.symm hz, unit]

/-- Only earlier (at least as heavy) columns can change an edge. -/
theorem triangular (D : Ends ι V) (hs : l.Pairwise fun e f => w f ≤ w e)
    (he : e ∈ l) (hlt : w f < w e) : entry D l e f = 0 := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem he
  have hne : f ∉ s ++ [e] := by
    simp only [List.mem_append,List.mem_singleton,not_or]
    exact ⟨fun hf => hlt.not_ge ((List.pairwise_append.mp hs).2.2 f hf e List.mem_cons_self),
      fun hf => hlt.ne (congrArg w hf)⟩
  rw [entry_prefix]
  simp [entry, unseen hne, Ends.B]

theorem entry_weighted (D : Ends ι V) (hn : l.Nodup)
    (hs : l.Pairwise fun e f => w f ≤ w e) (hw : ∀ e ∈ l, 0 ≤ w e)
    (he : e ∈ l) (hf : f ∈ l) : w e * |entry D l e f| ≤ w f := by
  rcases lt_or_ge (w f) (w e) with h|h
  · simpa [triangular D hs he h] using hw _ hf
  · exact (mul_le_of_le_one_right (hw _ he) (entry_abs D hn he f)).trans h

theorem complement_weighted (D : Ends ι V) (hn : l.Nodup)
    (hs : l.Pairwise fun e f => w f ≤ w e) (hw : ∀ e ∈ l, 0 ≤ w e)
    (he : e ∈ l) (hf : f ∈ l) : w e * |unit f e - entry D l e f| ≤ w f := by
  by_cases h : f = e
  · subst f
    rcases diagonal D hn he with hd|hd <;> simp [unit,hd,hw _ he]
  · simpa [unit,h] using entry_weighted D hn hs hw he hf

end
end WM.Tree
