import BinaryNear.Model
import BinaryNear.Union

/-!
The two scans rebuild connectivity from scratch after each batch.
A fixed edge deleted by a test is not used to identify two vertices
in a later round.
-/
namespace WM.BinaryNear
open Near DSU Finset
noncomputable section

def first (n : ℕ) (t : Table) (e : EdgeR) :=
  link n t (find n t (front e)) (find n t (back e))
def start (n : ℕ) (l : EList) := l.foldl (first n) .empty
abbrev Acc := Table × Split
def appendAt (n : ℕ) (u : Acc) (e : EdgeR) : Acc :=
  let i := find n u.1 (front e)
  let j := find n u.1 (back e)
  if i=j then (u.1,u.2.1,e::u.2.2)
  else (link n u.1 i j,e::u.2.1,u.2.2)

def merge (n : ℕ) (z : Split) :=
  (z.2.foldl (appendAt n) (start n z.1,z.1,[])).2

variable {n q L : ℕ} {e : EdgeR} {l : EList} {s r : ℕ → ℕ}
  {t : Table} {z : Split} {u : Acc}

theorem Fuses_applied (h : Fuses s r (s (front e)) (s (back e))) (p : ℕ → ℝ)
    (hp : ∀ i, p (s i) = p i) (he : gap p e=0) : ∀ i, p (r i)=p i := by
  have hh := sub_eq_zero.mp he
  intro i
  rcases h with h|h <;> rw [h,Function.comp_apply,join] <;> split
  · rename_i eq
    rw [hp,hh,← hp (back e),← eq,hp]
  · exact hp i
  · rename_i eq
    rw [hp,← hh,← hp (front e),← eq,hp]
  · exact hp i

theorem load (h : Inside n l) (ht : Tracks n t s) :
    ∃ r, Tracks n (l.foldl (first n) t) r ∧ Flat r l ∧
      (∀ i j, s i=s j → r i=r j) ∧
      ∀ p : ℕ → ℝ, (∀ i, p (s i)=p i) → (∀ e ∈ l, gap p e=0) → ∀ i, p (r i)=p i := by
  induction l generalizing t s with
  | nil => exact ⟨s,ht,by simp [Flat],fun _ _ h => h,fun _ hp _ => hp⟩
  | cons e l ih =>
    obtain ⟨ha,hb⟩ := h _ List.mem_cons_self
    obtain ⟨he,ru⟩ := ht.find ha
    obtain ⟨hf,rv⟩ := ht.find hb
    obtain ⟨r,hr,hh⟩ := ht.merge ru rv
    have hut : Tracks n (first n t e) r := by rw [first,he,hf]; exact hr
    obtain ⟨z,hz,hk,hm,hp⟩ := ih (fun _ hs => h _ (List.mem_cons_of_mem _ hs)) hut
    refine ⟨z,hz,?_,fun i j h => hm i j (hh.equal h),?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hm _ _ hh.connected
      · exact hk _ ha
    · intro p he hg
      exact hp p (Fuses_applied hh p he (hg _ List.mem_cons_self))
        (fun _ ha => hg _ (List.mem_cons_of_mem _ ha))

theorem build (h : Inside n l) : ∃ s, Tracks n (start n l) s ∧ Flat s l ∧ Represents s l := by
  obtain ⟨s,ht,hf,_,hr⟩ := load h (Tracks.empty _)
  exact ⟨s,ht,hf,fun p hp => hr p (fun _ => rfl) hp⟩

theorem Free.add (h : Free l) (hf : Flat s l) (hne : s (front e) ≠ s (back e)) :
    Free (e::l) := by
  intro c
  obtain ⟨p,hp⟩ := h c
  let d := c e - gap p e
  let q := fun i => p i + (if s i = s (front e) then d else 0)
  refine ⟨q,fun a ha => ?_⟩
  rcases List.mem_cons.mp ha with rfl|ha
  · unfold gap
    dsimp only [q]
    rw [if_pos rfl,if_neg (Ne.symm hne)]
    unfold d gap; ring
  · rw [← hp a ha]
    dsimp only [gap,q]
    rw [hf a ha]; ring

def Untouched (s r : ℕ → ℕ) (D : Finset ℕ) :=
  ∀ x ∉ D, ∀ i, r i=x ↔ s i=x

structure Prefix (n : ℕ) (s : ℕ → ℕ) (u : Acc) : Prop where
  tracks : Tracks n u.1 s
  free : Free u.2.1
  flat : Flat s (all u.2)

structure Result (n : ℕ) (s : ℕ → ℕ) (u : Acc) (l : EList) (v : Acc)
    (r : ℕ → ℕ) (D : Finset ℕ) : Prop where
  finish : Prefix n r v
  perm : (all u.2 ++ l).Perm (all v.2)
  count : D.card + 2*u.2.1.length ≤ 2*v.2.1.length
  keep : Untouched s r D

theorem one (h : Prefix n s u) (he : front e<2^n ∧ back e<2^n) :
    ∃ r D, Result n s u [e] (appendAt n u e) r D := by
  obtain ⟨ha,ru⟩ := h.tracks.find he.1
  obtain ⟨hb,rv⟩ := h.tracks.find he.2
  dsimp only [appendAt]
  rw [ha,hb]
  split
  · rename_i he
    refine ⟨s,∅,⟨h.tracks,h.free,?_⟩,?_,by simp,fun _ _ _ => Iff.rfl⟩
    · intro a ha
      simp only [all,List.mem_append,List.mem_cons] at ha
      rcases ha with ha|rfl|ha
      · exact h.flat _ (List.mem_append.mpr (.inl ha))
      · exact he
      · exact h.flat _ (List.mem_append.mpr (.inr ha))
    · dsimp only [all]
      rw [List.append_assoc]
      exact (List.perm_middle (a:=e) (l₁:=u.2.2) (l₂:=[]) |>.trans
        (by simp)).append_left _
  · rename_i hn
    obtain ⟨r,hr,hj⟩ := h.tracks.merge ru rv
    refine ⟨r,{s (front e),s (back e)},⟨hr,h.free.add
      (fun a ha => h.flat a (List.mem_append.mpr (.inl ha))) hn,?_⟩,?_,?_,?_⟩
    · intro a ha
      change a ∈ (e::u.2.1) ++ u.2.2 at ha
      rw [List.cons_append,List.mem_cons] at ha
      rcases ha with rfl|ha
      · exact hj.connected
      · exact hj.equal (h.flat a ha)
    · dsimp only [all]
      rw [List.cons_append]
      exact (List.perm_middle (a:=e) (l₁:=all u.2) (l₂:=[]) |>.trans (by simp [all]))
    · have := card_insert_le (s (front e)) ({s (back e)} : Finset ℕ)
      rw [card_singleton] at this
      dsimp only [List.length_cons]
      omega
    · intro x hx i
      simp only [mem_insert,mem_singleton,not_or] at hx
      exact hj.fresh i x hx.1 hx.2


theorem many (h : Prefix n s u) (hi : Inside n l) :
    ∃ r D, Result n s u l (l.foldl (appendAt n) u) r D := by
  induction l generalizing s u with
  | nil => exact ⟨s,∅,h,by simp,by simp,fun _ _ _ => Iff.rfl⟩
  | cons e l ih =>
    rw [List.foldl_cons]
    obtain ⟨w,A,hw⟩ := one h (hi e List.mem_cons_self)
    obtain ⟨r,B,hr⟩ := ih hw.finish (fun _ he => hi _ (List.mem_cons_of_mem _ he))
    refine ⟨r,A ∪ B,hr.finish,?_,?_,?_⟩
    · have hh := (hw.perm.append_right l).trans hr.perm
      rw [List.append_assoc] at hh
      exact hh
    · have := card_union_le A B
      have := hw.count
      have := hr.count
      omega
    · intro x hx i
      rw [mem_union,not_or] at hx
      exact (hr.keep x hx.2 i).trans (hw.keep x hx.1 i)

/-- Every vertex incident with an edge of the quotient must have
participated in some successful merge. -/
theorem touched {D : Finset ℕ} (hu : Untouched s r D)
    (hf : Flat r l) (hn : ∀ e ∈ l, s (front e) ≠ s (back e)) :
    (contracted s).vertices l.toFinset ⊆ D := by
  intro x hx
  by_contra no
  have h := hu x no
  rcases mem_union.mp hx with ha|ha
  · obtain ⟨e,he,heq⟩ := mem_image.mp ha
    have he := List.mem_toFinset.mp he
    exact hn e he (heq.trans ((h (back e)).mp ((hf _ he).symm.trans ((h _).mpr heq))).symm)
  · obtain ⟨e,he,heq⟩ := mem_image.mp ha
    have he := List.mem_toFinset.mp he
    exact hn e he (((h (front e)).mp ((hf _ he).trans ((h _).mpr heq))).trans heq.symm)

/-- The contraction is recomputed on the surviving free edges, so a
deleted parent edge cannot leave behind a spurious identification. -/
theorem merge_spec (hg : Good L q (all z)) (hf : Free z.1)
    (hw : ∀ t ∈ tests (bound L), Witness q t z) :
    let y := merge (L+1) z
    (all z).Perm (all y) ∧ Free y.1 ∧ 4*y.2.length ≤ 3*z.2.length := by
  let n := L+1
  have hu : Inside n z.1 := fun _ he => hg.inside _ (List.mem_append.mpr (.inl he))
  have hv : Inside n z.2 := fun _ he => hg.inside _ (List.mem_append.mpr (.inr he))
  obtain ⟨s,ht,he,hr⟩ := build hu
  let g := contracted s
  let E := z.2.toFinset
  have hb : g.vertices E ⊆ range (2^n) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (ht.find (hv e (List.mem_toFinset.mp he)).1).2.valid
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (ht.find (hv e (List.mem_toFinset.mp he)).2).2.valid
  have hsize : (g.vertices E).card < 2^depth L :=
    lt_of_le_of_lt ((card_le_card hb).trans (card_range _).le)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have sep := separates hg hr hw
  have sparse : E.card ≤ 2*(g.vertices E).card := sep.sparse hsize
  have ho : ∀ e ∈ z.2, s (front e) ≠ s (back e) := by
    intro e he
    obtain ⟨p,hp,_⟩ := sep {e} (singleton_subset_iff.mpr (List.mem_toFinset.mpr he))
      (by rw [card_singleton]; unfold depth; omega) e (mem_singleton_self _)
    exact fun he => hp (congrArg p he)
  let u : Acc := (start n z.1,z.1,[])
  have hstart : Prefix n s u := ⟨ht,hf,by simpa [all,u]⟩
  obtain ⟨r,D,hd⟩ := many hstart hv
  let y := merge n z
  have perm : (all z).Perm (all y) := by
    have h := hd.perm
    change ((z.1 ++ []) ++ z.2).Perm (all y) at h
    rw [List.append_nil] at h
    exact h
  have hk : Flat r z.2 :=
    fun e he => hd.finish.flat e (perm.subset (List.mem_append.mpr (.inr he)))
  have cover : g.vertices E ⊆ D := touched hd.keep hk ho
  have hl : E.card=z.2.length :=
    List.toFinset_card_of_nodup (List.Nodup.of_append_right (hg.numbered.of_map _))
  have hc : D.card + 2*z.1.length ≤ 2*y.1.length := hd.count
  have hm := card_le_card cover
  have hz : z.1.length+z.2.length=y.1.length+y.2.length := by
    simpa [all] using perm.length_eq
  refine ⟨perm,hd.finish.free,?_⟩
  change 4*y.2.length ≤ 3*z.2.length
  omega

end
end WM.BinaryNear
