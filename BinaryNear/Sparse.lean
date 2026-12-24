import Near.Leaf

/-!
A local gradient test forces linear sparsity. No connected-component
oracle or girth algorithm occurs in the program. This module only proves
a counting inequality for the quotient after one batch of binary tests.
-/
namespace WM.BinaryNear
open Near Finset
noncomputable section

structure EndsOf where
  a : EdgeR → ℕ
  b : EdgeR → ℕ

namespace EndsOf
variable (g : EndsOf) (E : Finset EdgeR) (x : ℕ)
def vertices := E.image g.a ∪ E.image g.b
def touch := E.filter fun e => g.a e = x ∨ g.b e = x
def Flat (p : ℕ → ℝ) := ∀ e ∈ E, p (g.a e) = p (g.b e)
def Reach (n o : ℕ) : Prop :=
  ∃ S ⊆ E, S.card ≤ n ∧ ∀ p, g.Flat S p → p x = p o

/-- On every small set of edges we can separate one edge from the
others with a price difference. This is hereditary under deletion. -/
def Separates (n : ℕ) :=
  ∀ S ⊆ E, S.card ≤ 2*n → ∀ e ∈ S, ∃ p : ℕ → ℝ,
    p (g.a e) ≠ p (g.b e) ∧ ∀ f ∈ S, f ≠ e → p (g.a f) = p (g.b f)

variable {g E x} {e : EdgeR} {A S : Finset EdgeR} {n o k : ℕ}
theorem amem (he : e ∈ E) : g.a e ∈ g.vertices E :=
  mem_union_left _ (mem_image_of_mem _ he)
theorem bmem (he : e ∈ E) : g.b e ∈ g.vertices E :=
  mem_union_right _ (mem_image_of_mem _ he)
theorem vertices_mono (h : A ⊆ E) : g.vertices A ⊆ g.vertices E :=
  union_subset (Subset.trans (image_mono _ h) subset_union_left)
    (Subset.trans (image_mono _ h) subset_union_right)
theorem touches (he : e ∈ g.touch E x) : x ∈ g.vertices E := by
  obtain ⟨he,h⟩ := mem_filter.mp he
  rcases h with h|h
  · exact h ▸ amem he
  · exact h ▸ bmem he

theorem Reach.later (h : g.Reach A x n o) (ha : A ⊆ S) :
    g.Reach S x (n+1) o := by
  obtain ⟨Z,hz,hc,hp⟩ := h
  exact ⟨Z,Subset.trans hz ha,hc.trans (Nat.le_succ _),hp⟩

theorem Reach.cross (h : g.Reach A x n o) (ha : A ⊆ S) (he : e ∈ S) {y : ℕ}
    (hx : ∀ p : ℕ → ℝ, p (g.a e) = p (g.b e) → p y = p x) :
    g.Reach S y (n+1) o := by
  obtain ⟨Z,hz,hc,hp⟩ := h
  refine ⟨insert e Z,insert_subset he (Subset.trans hz ha),
    (card_insert_le ..).trans (Nat.add_le_add_right hc 1),fun p h => ?_⟩
  exact (hx p (h _ (mem_insert_self ..))).trans (hp p (fun f hf => h f (mem_insert_of_mem hf)))

theorem Separates.fresh (h : g.Separates E k) (ha : A ⊆ E) (hn : n < k)
    (he : e ∈ E \ A) (hx : g.Reach A (g.a e) n o) (hy : g.Reach A (g.b e) n o) :
    False := by
  obtain ⟨X,hX,cX,pX⟩ := hx
  obtain ⟨Y,hY,cY,pY⟩ := hy
  obtain ⟨he,hnm⟩ := mem_sdiff.mp he
  have hxy := union_subset hX hY
  obtain ⟨p,hp,hz⟩ := h (insert e (X ∪ Y)) (insert_subset he (Subset.trans hxy ha))
    (by have := card_insert_le e (X ∪ Y); have := card_union_le X Y; omega) e (mem_insert_self ..)
  have hs : g.Flat (X ∪ Y) p :=
    fun f hf => hz f (mem_insert_of_mem hf) (fun h => hnm (h ▸ hxy hf))
  exact hp ((pX p fun f hf => hs f (mem_union_left _ hf)).trans
    (pY p fun f hf => hs f (mem_union_right _ hf)).symm)

def near (g : EndsOf) (X : Finset ℕ) (e : EdgeR) :=
  if g.a e ∈ X then g.a e else g.b e
def far (g : EndsOf) (X : Finset ℕ) (e : EdgeR) :=
  if g.a e ∈ X then g.b e else g.a e
variable {X : Finset ℕ}

theorem oriented (g : EndsOf) (X : Finset ℕ) (e : EdgeR) (p : ℕ → ℝ) :
    p (g.near X e) = p (g.far X e) ↔ p (g.a e) = p (g.b e) := by
  unfold near far; split <;> simp [eq_comm]
theorem far_mem (he : e ∈ E) : g.far X e ∈ g.vertices E := by
  unfold far; split
  · exact bmem he
  · exact amem he

def outward (g : EndsOf) (E A : Finset EdgeR) (X : Finset ℕ) :=
  X.biUnion (g.touch (E \ A))

theorem out_mem (h : e ∈ g.outward E A X) :
    e ∈ E \ A ∧ g.near X e ∈ X := by
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp h
  obtain ⟨he,h⟩ := mem_filter.mp h
  refine ⟨he,?_⟩
  unfold near
  split
  · assumption
  · rcases h with h|h <;> subst u <;> trivial

theorem Separates.noreturn (h : g.Separates E k) (ha : A ⊆ E) (hn : n < k)
    (hx : ∀ x ∈ X, g.Reach A x n o) (he : e ∈ g.outward E A X) :
    ¬ g.Reach A (g.far X e) n o := by
  obtain ⟨hf,hv⟩ := out_mem he
  have hu := hx _ hv
  unfold near at hu
  unfold far
  split <;> split at hu
  · exact fun hy => h.fresh ha hn hf hu hy
  · contradiction
  · contradiction
  · exact fun hy => h.fresh ha hn hf hy hu


theorem Separates.unique (h : g.Separates E k) (ha : A ⊆ E) (hn : n < k)
    (hx : ∀ x ∈ X, g.Reach A x n o) :
    Set.InjOn (g.far X) ↑(g.outward E A X) := by
  intro e he f hf heq
  by_contra hne
  obtain ⟨he',hae⟩ := out_mem (show e ∈ g.outward E A X from he)
  obtain ⟨hf',haf⟩ := out_mem (show f ∈ g.outward E A X from hf)
  obtain ⟨heE,heA⟩ := mem_sdiff.mp he'
  obtain ⟨hfE,_⟩ := mem_sdiff.mp hf'
  obtain ⟨U,hU,cU,pU⟩ := hx _ hae
  obtain ⟨V,hV,cV,pV⟩ := hx _ haf
  have huv := union_subset hU hV
  obtain ⟨p,hp,hz⟩ := h (insert e (insert f (U ∪ V)))
    (insert_subset heE (insert_subset hfE (Subset.trans huv ha)))
    (by have := card_insert_le e (insert f (U ∪ V)); have := card_insert_le f (U ∪ V)
        have := card_union_le U V; omega) e (mem_insert_self ..)
  have hq : g.Flat (U ∪ V) p := fun a hm =>
    hz a (mem_insert_of_mem (mem_insert_of_mem hm)) (fun he => heA (he ▸ huv hm))
  have hnear : p (g.near X e) = p (g.near X f) :=
    (pU p fun a ha => hq a (mem_union_left _ ha)).trans
    (pV p fun a ha => hq a (mem_union_right _ ha)).symm
  have hv := (g.oriented X f p).mpr (hz f (mem_insert_of_mem (mem_insert_self ..)) (Ne.symm hne))
  apply hp
  apply (g.oriented X e p).mp
  rw [heq,hnear,hv]

theorem Separates.growth (h : g.Separates E k) (ha : A ⊆ E) (hn : n < k)
    (hx : ∀ x ∈ X, g.Reach A x n o)
    (hd : ∀ x ∈ X, 2 ≤ (g.touch (E \ A) x).card) :
    2*X.card ≤ (g.outward E A X).card := by
  have hm : ∀ x ∈ X, ∀ e ∈ g.touch (E \ A) x, x = g.near X e := by
    intro x hx' e he
    have hn' := h.noreturn ha hn hx (e:=e) (mem_biUnion.mpr ⟨x,hx',he⟩)
    obtain ⟨_,h'⟩ := mem_filter.mp he
    have hu : g.far X e ≠ x := fun eq => hn' (eq.symm ▸ hx _ hx')
    unfold near
    unfold far at hu
    split <;> split at hu <;> grind
  have hs : (X : Set ℕ).PairwiseDisjoint (g.touch (E \ A)) := by
    intro x hx y hy hn
    exact disjoint_left.mpr fun e he hf => hn ((hm _ hx _ he).trans (hm _ hy _ hf).symm)
  rw [outward,card_biUnion hs,Nat.mul_comm]
  have hi := sum_le_sum (s:=X) (f:=fun _ => 2) (g:=fun x => (g.touch (E \ A) x).card) hd
  simpa using hi

structure Wave (g : EndsOf) (E : Finset EdgeR) (o n : ℕ) (A : Finset EdgeR)
    (X : Finset ℕ) : Prop where
  sub : A ⊆ E
  reach : ∀ x ∈ g.vertices A, g.Reach A x n o
  frontier : ∀ x ∈ X, g.Reach A x n o
  inside : X ⊆ g.vertices E
  thin : ∀ x ∈ X, (g.touch A x).card ≤ 1
  many : 2^n ≤ X.card

theorem Separates.double (h : g.Separates E k) (hn : n < k)
    (hd : ∀ x ∈ g.vertices E, 3 ≤ (g.touch E x).card) (s : g.Wave E o n A X) :
    g.Wave E o (n+1) (A ∪ g.outward E A X) ((g.outward E A X).image (g.far X)) := by
  let B := g.outward E A X
  have ha : A ⊆ A ∪ B := subset_union_left
  have hb : B ⊆ E := fun e he => (mem_sdiff.mp (out_mem he).1).1
  have inj := h.unique s.sub hn s.frontier
  have outside : ∀ e ∈ B, g.far X e ∉ g.vertices A :=
    fun e he hm => h.noreturn s.sub hn s.frontier he (s.reach _ hm)
  have reachB : ∀ e ∈ B, g.Reach (A ∪ B) (g.far X e) (n+1) o := by
    intro e he
    exact (s.frontier _ (out_mem he).2).cross ha (mem_union_right _ he)
      (fun p hp => ((g.oriented X e p).mpr hp).symm)
  have cover : ∀ e ∈ B, ∀ y, g.a e = y ∨ g.b e = y →
      g.near X e = y ∨ g.far X e = y := by
    intro e _ y hy
    unfold near far
    split <;> tauto
  have both : ∀ e ∈ A ∪ B, ∀ y, g.a e = y ∨ g.b e = y →
      g.Reach (A ∪ B) y (n+1) o := by
    intro e he y hy
    rcases mem_union.mp he with he|he
    · exact (s.reach _ (touches (mem_filter.mpr ⟨he,hy⟩))).later ha
    · rcases cover _ he _ hy with hz|hz <;> subst y
      · exact (s.frontier _ (out_mem he).2).later ha
      · exact reachB _ he
  constructor
  · exact union_subset s.sub hb
  · intro y hy
    rcases mem_union.mp hy with h|h
    · obtain ⟨e,he,heq⟩ := mem_image.mp h; exact both e he _ (.inl heq)
    · obtain ⟨e,he,heq⟩ := mem_image.mp h; exact both e he _ (.inr heq)
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact reachB e he
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact far_mem (hb he)
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    suffices g.touch (A ∪ B) (g.far X e) ⊆ {e} by
      exact (card_le_card this).trans (by simp)
    intro f hf
    obtain ⟨hf,hh⟩ := mem_filter.mp hf
    rcases mem_union.mp hf with hf|hf
    · exact (outside e he (touches (mem_filter.mpr ⟨hf,hh⟩))).elim
    · rcases cover f hf _ hh with ht|ht
      · have hf' := s.frontier _ (out_mem hf).2
        exact (h.noreturn s.sub hn s.frontier he (ht ▸ hf')).elim
      · exact mem_singleton.mpr (inj hf he ht)
  · rw [card_image_of_injOn inj,pow_succ']
    apply le_trans (Nat.mul_le_mul_left _ s.many)
    apply h.growth s.sub hn s.frontier
    intro x hx
    have hs : g.touch E x ⊆ g.touch (E \ A) x ∪ g.touch A x := by
      intro e he
      obtain ⟨he,hu⟩ := mem_filter.mp he
      by_cases ha : e ∈ A
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,hu⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,ha⟩,hu⟩)
    have := (card_le_card hs).trans (card_union_le ..)
    have := hd x (s.inside hx)
    have := s.thin x hx
    omega


theorem Separates.peel (h : g.Separates E k) (small : (g.vertices E).card < 2^k)
    (he : E.Nonempty) : ∃ x ∈ g.vertices E, (g.touch E x).card ≤ 2 := by
  by_contra! no
  obtain ⟨e,he⟩ := he
  let o := g.a e
  have ho : o ∈ g.vertices E := amem he
  have growth (n : ℕ) (hn : n ≤ k) : ∃ A X, g.Wave E o n A X := by
    induction n with
    | zero =>
      refine ⟨∅,{o},empty_subset _,?_,?_,singleton_subset_iff.mpr ho,?_,by simp⟩
      · simp [vertices]
      · intro x hx
        rw [mem_singleton.mp hx]
        exact ⟨∅,Subset.rfl,by simp,fun _ _ => rfl⟩
      · simp [touch]
    | succ n ih =>
      obtain ⟨A,X,s⟩ := ih (by omega)
      exact ⟨_,_,h.double hn no s⟩
  obtain ⟨A,X,s⟩ := growth k le_rfl
  exact small.not_ge (s.many.trans (card_le_card s.inside))

theorem Separates.sparse (h : g.Separates E k) (small : (g.vertices E).card < 2^k) :
    E.card ≤ 2*(g.vertices E).card := by
  suffices ∀ n : ℕ, ∀ S ⊆ E, S.card ≤ n → S.card ≤ 2*(g.vertices S).card from
    this _ E Subset.rfl le_rfl
  intro n
  induction n with
  | zero => intro S _ hs; omega
  | succ n ih =>
    intro S hs hn
    by_cases he : S.Nonempty
    · have hz : g.Separates S k := fun U hu => h U (Subset.trans hu hs)
      obtain ⟨x,hx,ht⟩ := hz.peel (lt_of_le_of_lt (card_le_card (vertices_mono hs)) small) he
      let U := g.touch S x
      have hu : U ⊆ S := filter_subset _ _
      have hp : 0 < U.card := by
        apply card_pos.mpr
        rcases mem_union.mp hx with h|h
        · obtain ⟨e,he,h⟩ := mem_image.mp h
          exact ⟨e,mem_filter.mpr ⟨he,.inl h⟩⟩
        · obtain ⟨e,he,h⟩ := mem_image.mp h
          exact ⟨e,mem_filter.mpr ⟨he,.inr h⟩⟩
      have hd : g.vertices (S \ U) ⊆ (g.vertices S).erase x := by
        intro y hy
        refine mem_erase.mpr ⟨?_,vertices_mono sdiff_subset hy⟩
        rintro rfl
        rcases mem_union.mp hy with hz|hz
        · obtain ⟨e,he,hy⟩ := mem_image.mp hz
          obtain ⟨he,hn⟩ := mem_sdiff.mp he
          exact hn (mem_filter.mpr ⟨he,.inl hy⟩)
        · obtain ⟨e,he,hy⟩ := mem_image.mp hz
          obtain ⟨he,hn⟩ := mem_sdiff.mp he
          exact hn (mem_filter.mpr ⟨he,.inr hy⟩)
      have hc := card_sdiff_add_card_eq_card hu
      have hr := ih (S \ U) (Subset.trans sdiff_subset hs) (by omega)
      have hh := card_le_card hd
      rw [card_erase_of_mem hx] at hh
      have := card_pos.mpr (show (g.vertices S).Nonempty from ⟨x,hx⟩)
      change U.card ≤ 2 at ht
      omega
    · rw [not_nonempty_iff_eq_empty.mp he]; simp

end EndsOf
end
end WM.BinaryNear
