import Near.Leaf

/-!
Union by size with a sparse parent table. The universe of cardinality
2^n is a proof device. No initialization or enumeration of it occurs.
-/
namespace WM.BinaryNear.DSU
open Machine Finset

abbrev Table := Trie.T (ℕ × ℕ)
def cell (n : ℕ) (t : Table) (i : ℕ) := Trie.lookup n t i (i,1)
def parent (n : ℕ) (t : Table) (i : ℕ) := (cell n t i).1
def mass (n : ℕ) (t : Table) (i : ℕ) := (cell n t i).2
def find (n : ℕ) (t : Table) (i : ℕ) := (parent n t)^[n] i
def set (n : ℕ) (t : Table) (i : ℕ) (a : ℕ × ℕ) :=
  Trie.set Trie.first n t i (some a)
def hook (n : ℕ) (t : Table) (u v : ℕ) : Table :=
  set n (set n t v (u,mass n t v)) u (u,mass n t u + mass n t v)
def link (n : ℕ) (t : Table) (i j : ℕ) : Table :=
  if i = j then t else
    if mass n t j ≤ mass n t i then hook n t i j else hook n t j i

def fiber (n : ℕ) (s : ℕ → ℕ) (i : ℕ) := (range (2^n)).filter fun j => s j=i
def join (u v x : ℕ) := if x=v then u else x

structure Root (n : ℕ) (t : Table) (s : ℕ → ℕ) (i : ℕ) : Prop where
  valid : i < 2^n
  parent : DSU.parent n t i=i
  fixed : s i=i

structure Tracks (n : ℕ) (t : Table) (s : ℕ → ℕ) : Prop where
  pos : ∀ i < 2^n, 0 < mass n t i
  count : ∀ i < 2^n, mass n t i ≤ (fiber n s (s i)).card
  points : ∀ i < 2^n, parent n t i < 2^n
  same : ∀ i < 2^n, s (parent n t i)=s i
  root : ∀ i < 2^n, parent n t i=i → s i=i
  grow : ∀ i < 2^n, parent n t i≠i → 2*mass n t i ≤ mass n t (parent n t i)

variable {n i j u v : ℕ} {t : Table} {s : ℕ → ℕ}

theorem Tracks.empty (n : ℕ) : Tracks n .empty id := by
  have he (i : ℕ) : cell n .empty i = (i,1) := by simp [cell,Trie.lookup]
  constructor
  · intro i _; simp [mass,he]
  · intro i hi
    simp only [mass,he]
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,rfl⟩⟩
  · intro i hi; simpa [parent,he] using hi
  · intro i _; simp [parent,he]
  · intro i _ _; rfl
  · intro i _ h; simp [parent,he] at h

theorem Tracks.upper (h : Tracks n t s) (hi : i<2^n) : mass n t i ≤ 2^n :=
  (h.count _ hi).trans ((card_le_card (filter_subset _ _)).trans (card_range _).le)

theorem Tracks.lookup (h : Tracks n t s) (hi : i<2^n) (a : ℕ)
    (ha : 2^n ≤ 2^a * mass n t i) :
    (parent n t)^[a] i=s i ∧ Root n t s (s i) := by
  induction a generalizing i with
  | zero =>
    rw [pow_zero,one_mul] at ha
    have he : parent n t i=i := by
      by_contra no
      have := h.grow _ hi no
      have := h.upper (h.points _ hi)
      have := h.pos _ hi
      omega
    rw [h.root _ hi he]
    exact ⟨rfl,hi,he,h.root _ hi he⟩
  | succ a ih =>
    by_cases he : parent n t i=i
    · rw [h.root _ hi he]
      exact ⟨Function.iterate_fixed he _,hi,he,h.root _ hi he⟩
    rw [Function.iterate_succ_apply,← h.same _ hi]
    apply ih (h.points _ hi)
    rw [pow_succ,mul_assoc] at ha
    exact ha.trans (Nat.mul_le_mul_left _ (h.grow _ hi he))

theorem Tracks.find (h : Tracks n t s) (hi : i<2^n) :
    DSU.find n t i=s i ∧ Root n t s (s i) :=
  h.lookup hi n (Nat.le_mul_of_pos_right _ (h.pos _ hi))

theorem cell_set (a : ℕ × ℕ) (hi : i<2^n) (hj : j<2^n) :
    cell n (set n t i a) j = if j=i then a else cell n t j := by
  unfold cell set Trie.lookup
  rw [Trie.get_set _ _ _ hi hj]
  split <;> rfl

theorem new_mass (hu : u<2^n) (hv : v<2^n) (hi : i<2^n) :
    mass n (hook n t u v) i = if i=u then mass n t u+mass n t v else mass n t i := by
  unfold mass hook
  rw [cell_set _ hu hi,cell_set _ hv hi]
  split
  · rfl
  · split
    · subst i; rfl
    · rfl

theorem new_parent (hu : u<2^n) (hv : v<2^n) (hi : i<2^n) :
    parent n (hook n t u v) i = if i=u then u else if i=v then u else parent n t i := by
  unfold parent hook
  rw [cell_set _ hu hi,cell_set _ hv hi]
  split
  · rfl
  · split <;> rfl

theorem larger (huv : u≠v) (n : ℕ) (s : ℕ → ℕ) :
    (fiber n s u).card + (fiber n s v).card ≤ (fiber n (join u v ∘ s) u).card := by
  have hd : Disjoint (fiber n s u) (fiber n s v) := by
    refine disjoint_left.mpr fun i hu hv =>
      huv ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro i hi
  rcases mem_union.mp hi with h|h
  · obtain ⟨hi,he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hi,by rw [Function.comp_apply,he]; simp [join]⟩
  · obtain ⟨hi,he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hi,by rw [Function.comp_apply,he]; simp [join]⟩

theorem grows (u v n i : ℕ) (s : ℕ → ℕ) :
    (fiber n s (s i)).card ≤ (fiber n (join u v ∘ s) ((join u v ∘ s) i)).card := by
  apply card_le_card
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj,congrArg (join u v) he⟩


theorem Tracks.attach (h : Tracks n t s) (ru : Root n t s u) (rv : Root n t s v)
    (hne : u≠v) (hsize : mass n t v ≤ mass n t u) :
    Tracks n (hook n t u v) (join u v ∘ s) := by
  have hu := ru.valid
  have hv := rv.valid
  have up (i : ℕ) (hi : i<2^n) : mass n t i ≤ mass n (hook n t u v) i := by
    rw [new_mass hu hv hi]
    split
    · subst i; exact Nat.le_add_right _ _
    · exact le_refl _
  constructor
  · intro i hi; exact (h.pos _ hi).trans_le (up _ hi)
  · intro i hi
    rw [new_mass hu hv hi]
    split
    · subst i
      have h1 := h.count u hu
      have h2 := h.count v hv
      rw [ru.fixed] at h1
      rw [rv.fixed] at h2
      rw [Function.comp_apply,ru.fixed,show join u v u=u by simp [join]]
      exact (Nat.add_le_add h1 h2).trans (larger hne _ _)
    · exact (h.count i hi).trans (grows ..)
  · intro i hi
    rw [new_parent hu hv hi]
    split
    · exact hu
    · split
      · exact hu
      · exact h.points _ hi
  · intro i hi
    rw [new_parent hu hv hi]
    split
    · subst i; rfl
    · split
      · subst i; simp [ru.fixed,rv.fixed,join]
      · exact congrArg (join u v) (h.same _ hi)
  · intro i hi hp
    rw [new_parent hu hv hi] at hp
    by_cases hiu : i=u
    · subst i; simp [ru.fixed,join]
    by_cases hiv : i=v
    · subst i; simp [hiu,hne] at hp
    rw [if_neg hiu,if_neg hiv] at hp
    simp [h.root _ hi hp,join,hiv]
  · intro i hi hp
    rw [new_parent hu hv hi] at hp ⊢
    split at hp
    · grind
    · rename_i hiu
      rw [if_neg hiu,new_mass hu hv hi,if_neg hiu]
      split
      · subst i
        rw [new_mass hu hv hu,if_pos rfl]
        omega
      · split at hp
        · contradiction
        · exact (h.grow _ hi hp).trans (up _ (h.points _ hi))

/-- The only relabelling used by the implementation is the fusion of
the two specified names. This specification also covers a redundant link. -/
def Fuses (s r : ℕ → ℕ) (u v : ℕ) :=
  r = join u v ∘ s ∨ r = join v u ∘ s

variable {r : ℕ → ℕ}

theorem Fuses.equal (h : Fuses s r u v) {a b : ℕ} (he : s a=s b) : r a=r b := by
  rcases h with rfl|rfl <;> simp only [Function.comp_apply,he]

theorem Fuses.connected (h : Fuses s r (s i) (s j)) : r i=r j := by
  rcases h with h|h <;> rw [h] <;> simp [join]

theorem Fuses.fresh (h : Fuses s r u v) (i x : ℕ) (hu : x≠u) (hv : x≠v) :
    r i=x ↔ s i=x := by
  rcases h with rfl|rfl <;> simp only [Function.comp_apply,join] <;> split <;> grind

theorem Tracks.merge (h : Tracks n t s) (ru : Root n t s u) (rv : Root n t s v) :
    ∃ r, Tracks n (link n t u v) r ∧ Fuses s r u v := by
  unfold link
  split
  · subst v
    exact ⟨s,h,.inl (by funext x; simp [join])⟩
  · rename_i hn
    split
    · exact ⟨_,h.attach ru rv hn (by assumption),.inl rfl⟩
    · exact ⟨_,h.attach rv ru (Ne.symm hn) (by omega),.inr rfl⟩

end WM.BinaryNear.DSU
