import WeightedMatching.Dual

/-!
# Alternating forest, represented by the alternatives it certifies

For every reached left vertex `u`, store the matching obtained by toggling
the tight path to `u`. It has the same right support as the current matching
and leaves `u` free. Each extension builds just one new list. All rows
incident to that vertex share a reference to the list.
-/
namespace WM

variable {W : Type} {E M P : Edges W} {e m : Edge W} {u v : ℕ}

/-- Remove the edge ending at a specified right vertex. -/
def removeAt (P : Edges W) (v : ℕ) : Edges W :=
  P.filter fun a => !(decide (dst a = v))

@[simp] theorem mem_removeAt : e ∈ removeAt P v ↔ e ∈ P ∧ dst e ≠ v := by
  simp [removeAt]

theorem free_removeAt (P : Edges W) (v : ℕ) : v ∉ (removeAt P v).map dst := by
  rintro h
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
  exact (mem_removeAt.mp ha).2 eq

structure Forest (W : Type) where
  alt : ℕ → Option (Edges W)
  seen : Finset ℕ

namespace Forest

def marked (F : Forest W) (u : ℕ) : Bool := (F.alt u).isSome

def boundary (F : Forest W) (e : Edge W) : Prop :=
  F.marked (src e) = true ∧ dst e ∉ F.seen

def balanced (F : Forest W) (e : Edge W) : Prop :=
  F.marked (src e) = true ↔ dst e ∈ F.seen

def start (M : Edges W) : Forest W where
  alt u := if u ∈ M.map src then none else some M
  seen := ∅

def grow (F : Forest W) (m : Edge W) (Q : Edges W) : Forest W where
  alt u := if u = src m then some Q else F.alt u
  seen := insert (dst m) F.seen

theorem marked_grow {F : Forest W} {Q : Edges W} :
    (F.grow m Q).marked u = true ↔ u = src m ∨ F.marked u = true := by
  by_cases h : u = src m <;> simp [marked, grow, h]

theorem balanced_grow {F : Forest W} {Q : Edges W} (hp : Matching E P)
    (hm : m ∈ P) (he : e ∈ P) (hb : F.balanced e) :
    (F.grow m Q).balanced e := by
  have eq : src e = src m ↔ dst e = dst m :=
    ⟨fun h => congrArg dst (hp.src_unique he hm h), fun h => congrArg src (hp.dst_unique he hm h)⟩
  unfold balanced at *
  rw [marked_grow, eq, hb]
  exact Finset.mem_insert.symm

end Forest

variable [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
variable {c : Edge W → W} {p : Prices W} {F : Forest W}

/-- An alternative frees the given vertex. All other free vertices
are in the forest at the common lower price. -/
structure Alternative (E : Edges W) (c : Edge W → W) (M : Edges W) (p : Prices W)
    (F : Forest W) (u : ℕ) (P : Edges W) : Prop where
  matching : Matching E P
  free : u ∉ P.map src
  support : ∀ v, v ∈ P.map dst ↔ v ∈ M.map dst
  outside : ∀ e ∈ M, dst e ∉ F.seen → e ∈ P
  balanced : ∀ e ∈ P, F.balanced e
  tight : ∀ e ∈ P, p.slack c e = 0
  other : ∀ z, z ∉ P.map src → z ≠ u → F.marked z = true ∧ p.a z = p.mu

structure SearchInv (E : Edges W) (c : Edge W → W) (M : Edges W)
    (p : Prices W) (F : Forest W) : Prop where
  dual : Dual E c M p
  roots : ∀ u, u ∉ M.map src → F.marked u = true
  balanced : ∀ e ∈ M, F.balanced e
  subset : ∀ v ∈ F.seen, v ∈ M.map dst
  paths : ∀ u P, F.alt u = some P → Alternative E c M p F u P

omit [LinearOrder W] [IsOrderedAddMonoid W] in
theorem Alternative.length (h : Alternative E c M p F u P) (hm : Matching E M) :
    P.length = M.length := by
  have hp := (List.perm_ext_iff_of_nodup h.matching.right hm.right).mpr h.support
  simpa using hp.length_eq

omit [IsOrderedAddMonoid W] in
theorem SearchInv.card (h : SearchInv E c M p F) : F.seen.card ≤ M.length := by
  have s : F.seen ⊆ (M.map dst).toFinset :=
    fun v hv => List.mem_toFinset.mpr (h.subset v hv)
  have hx := Finset.card_le_card s
  rwa [List.toFinset_card_of_nodup h.dual.matching.right, List.length_map] at hx

omit [IsOrderedAddMonoid W] in
theorem SearchInv.start (h : Dual E c M p) : SearchInv E c M p (Forest.start M) := by
  have root : ∀ z, z ∉ M.map src → (Forest.start M).marked z = true := by
    intro z hz
    simp [Forest.marked, Forest.start, hz]
  have bal : ∀ e ∈ M, (Forest.start M).balanced e := by
    intro e he
    simp [Forest.balanced, Forest.marked, Forest.start, src_mem he]
  refine ⟨h, root, bal, by simp [Forest.start], ?_⟩
  intro z Q hq
  by_cases hz : z ∈ M.map src
  · simp [Forest.start, hz] at hq
  · simp [Forest.start, hz] at hq
    subst Q
    exact ⟨h.matching, hz, fun _ => Iff.rfl, fun _ he _ => he, bal, h.tight,
      fun z hz _ => ⟨root z hz, h.freeL z hz⟩⟩

/-- Dual change at the boundary of the alternating forest. -/
def Prices.shift (p : Prices W) (F : Forest W) (d : W) : Prices W where
  a u := if F.marked u then p.a u - d else p.a u
  b v := if v ∈ F.seen then p.b v + d else p.b v
  mu := p.mu - d

variable {d : W}

omit [LinearOrder W] [IsOrderedAddMonoid W] in
theorem Prices.shift_balanced (hb : F.balanced e) :
    (p.shift F d).slack c e = p.slack c e := by
  unfold Prices.slack Prices.shift
  by_cases hy : dst e ∈ F.seen <;> simp [hy, show F.marked (src e) = true ↔ _ from hb]

omit [LinearOrder W] [IsOrderedAddMonoid W] in
theorem Prices.shift_boundary (hb : F.boundary e) :
    (p.shift F d).slack c e = p.slack c e - d := by
  simp only [Prices.slack, Prices.shift, hb.1, if_true, if_neg hb.2]
  abel

theorem SearchInv.shift (h : SearchInv E c M p F) (hd : 0 ≤ d) (hmu : d ≤ p.mu)
    (hmin : ∀ e ∈ E, F.boundary e → d ≤ p.slack c e) :
    SearchInv E c M (p.shift F d) F := by
  have hfeas : ∀ e ∈ E, 0 ≤ (p.shift F d).slack c e := by
    intro a ha
    by_cases hl : F.marked (src a) = true
    · by_cases hr : dst a ∈ F.seen
      · rw [Prices.shift_balanced (show F.balanced a from iff_of_true hl hr)]
        exact h.dual.feasible a ha
      · rw [Prices.shift_boundary (show F.boundary a from ⟨hl,hr⟩)]
        exact sub_nonneg.mpr (hmin a ha ⟨hl,hr⟩)
    · have hf := h.dual.feasible a ha
      by_cases hr : dst a ∈ F.seen
      · simp only [Prices.slack, Prices.shift, if_neg hl, if_pos hr] at *
        exact hf.trans (sub_le_sub (add_le_add le_rfl (le_add_of_nonneg_right hd)) le_rfl)
      · simpa only [Prices.slack, Prices.shift, if_neg hl, if_neg hr] using hf
  have next : Dual E c M (p.shift F d) := by
    refine ⟨h.dual.matching, sub_nonneg.mpr hmu, ?_, ?_, ?_, ?_, hfeas, ?_⟩
    · intro z
      simp only [Prices.shift]
      split
      · exact sub_le_sub (h.dual.left z) le_rfl
      · exact (sub_le_self _ hd).trans (h.dual.left z)
    · intro z
      simp only [Prices.shift]
      split
      · exact add_nonneg (h.dual.right z) hd
      · exact h.dual.right z
    · intro z hz
      simp [Prices.shift, h.roots z hz, h.dual.freeL z hz]
    · intro z hz
      have hn : z ∉ F.seen := fun ha => hz (h.subset z ha)
      simp [Prices.shift, hn, h.dual.freeR z hz]
    · intro a ha
      rw [Prices.shift_balanced (h.balanced a ha), h.dual.tight a ha]
  refine ⟨next, h.roots, h.balanced, h.subset, ?_⟩
  intro z Q hq
  have k := h.paths z Q hq
  refine ⟨k.matching, k.free, k.support, k.outside, k.balanced, ?_, ?_⟩
  · intro a ha
    rw [Prices.shift_balanced (k.balanced a ha), k.tight a ha]
  · intro y hy he
    obtain ⟨hmark, hp⟩ := k.other y hy he
    exact ⟨hmark, by simp [Prices.shift, hmark, hp]⟩

end WM
