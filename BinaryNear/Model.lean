import BinaryNear.Reduce
import BinaryNear.Buckets
import BinaryNear.Sparse
import Near.Restore

/-!
The active graph is a pair of disjoint lists of original edge records.
Both lists are filtered by every binary test. Only regrouping changes
the list order. The first list admits every edge labelling as a gradient.
-/
namespace WM.BinaryNear
open Near Finset
noncomputable section

abbrev Split := EList × EList
def all (z : Split) := z.1 ++ z.2
def front (e : EdgeR) := Direct.left (src e)
def back (e : EdgeR) := Direct.right (dst e)
def gap (p : ℕ → ℝ) (e : EdgeR) := p (front e) - p (back e)
def Free (l : EList) := ∀ c : EdgeR → ℝ, ∃ p : ℕ → ℝ, ∀ e ∈ l, gap p e=c e
def Inside (n : ℕ) (l : EList) := ∀ e ∈ l, front e < 2^n ∧ back e < 2^n

structure Good (L q : ℕ) (l : EList) : Prop where
  numbered : (l.map number).Nodup
  limits : ∀ e ∈ l, src e < q ∧ dst e < q
  simple : (l.map (address q)).Nodup
  size : l.length+(q+q) ≤ 2^L
  feasible : ∃ m, Matching l m ∧ m.length = q

variable {L q n : ℕ} {l m : EList} {e : EdgeR} {z : Split}

theorem Free.empty : Free [] := fun _ => ⟨fun _ => 0,by simp⟩
theorem Free.sub (h : Free l) (hs : m ⊆ l) : Free m := by
  intro c
  obtain ⟨p,hp⟩ := h c
  exact ⟨p,fun e he => hp e (hs he)⟩

def Good.graph (h : Good L q l) : Instance ℝ := ⟨q,q,l,h.numbered,h.limits⟩
theorem Good.perfect (h : Good L q l) : ∃ m, Perfect h.graph m := by
  obtain ⟨m,hm,hr⟩ := h.feasible
  exact ⟨m, (Matching.perfect_iff (G:=h.graph) hm).mpr ⟨hr,hr⟩⟩

theorem Good.perm (h : Good L q l) (p : l.Perm m) : Good L q m := by
  obtain ⟨u,hu,he⟩ := h.feasible
  exact ⟨(p.map _).nodup_iff.mp h.numbered,fun e he => h.limits e (p.mem_iff.mpr he),
    (p.map _).nodup_iff.mp h.simple,by rw [← p.length_eq]; exact h.size,
    u,⟨fun _ ha => p.mem_iff.mp (hu.sub ha),hu.left,hu.right⟩,he⟩

theorem Good.small (h : Good L q l) : q ≤ 2^L := by have := h.size; omega
theorem Good.length (h : Good L q l) : l.length ≤ 2^L := by have := h.size; omega
theorem Good.inside (h : Good L q l) : Inside (L+1) l := by
  intro e he
  have := h.limits e he
  have := h.small
  rw [pow_succ]
  unfold front back Direct.left Direct.right
  omega

theorem Good.address_lt (h : Good L q l) (he : e ∈ l) : address q e < 2^(2*L) := by
  obtain ⟨hu,hv⟩ := h.limits e he
  calc
    address q e < (src e+1)*q := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hv _
    _ ≤ 2^L*2^L := Nat.mul_le_mul (Nat.le_trans hu h.small) h.small
    _ = _ := by rw [two_mul L,pow_add]

def Flat (s : ℕ → ℕ) (l : EList) := ∀ e ∈ l, s (front e)=s (back e)
def Represents (s : ℕ → ℕ) (l : EList) :=
  ∀ p : ℕ → ℝ, (∀ e ∈ l, gap p e=0) → ∀ i, p (s i) = p i

def contracted (s : ℕ → ℕ) : EndsOf :=
  ⟨fun e => s (front e), fun e => s (back e)⟩

def color (q : ℕ) (t : Trial) (e : EdgeR) : ℝ :=
  if bucket t (address q e) then 1 else 0

def Witness (q : ℕ) (t : Trial) (z : Split) :=
  ∃ p : ℕ → ℝ, (∀ e ∈ z.1, gap p e=0) ∧ ∀ e ∈ z.2, gap p e=color q t e

def Refines (z w : Split) := z.1 ⊆ w.1 ∧ z.2 ⊆ w.2

theorem Refines.total {z w : Split} (h : Refines z w) : all z ⊆ all w :=
  fun _ he => List.mem_append.mpr ((List.mem_append.mp he).imp (fun ha => h.1 ha) (fun ha => h.2 ha))

theorem Refines.trans {z w u : Split} (h : Refines z w) (a : Refines w u) :
    Refines z u := ⟨List.Subset.trans h.1 a.1,List.Subset.trans h.2 a.2⟩

theorem Witness.refine {t : Trial} {w : Split} (h : Witness q t z) (r : Refines w z) :
    Witness q t w := by
  obtain ⟨p,hf,ha⟩ := h
  exact ⟨p,fun e he => hf e (r.1 he),fun e he => ha e (r.2 he)⟩

theorem separates (h : Good L q (all z)) {s : ℕ → ℕ}
    (hr : Represents s z.1) (ht : ∀ t ∈ tests (bound L), Witness q t z) :
    (contracted s).Separates z.2.toFinset (depth L) := by
  intro S hs hn e he
  have hm : ∀ f ∈ S, f ∈ z.2 := fun _ hf => List.mem_toFinset.mp (hs hf)
  have hin : ∀ f ∈ S, f ∈ all z := fun f hf => List.mem_append.mpr (.inr (hm f hf))
  have hi : Set.InjOn (address q) S :=
    fun a ha b hb => List.inj_on_of_nodup_map h.simple (hin _ ha) (hin _ hb)
  obtain ⟨t,ht',hee,hf⟩ := single (fun a ha => h.address_lt (hin a ha)) hi hn he
  obtain ⟨p,hp,hc⟩ := ht t ht'
  refine ⟨p,?_,?_⟩
  · change p (s (front e)) ≠ p (s (back e))
    rw [hr p hp,hr p hp]
    have hu := hc e (hm e he)
    rw [gap,color,if_pos hee] at hu
    exact fun h => one_ne_zero (hu.symm.trans (sub_eq_zero.mpr h))
  · intro f ha hne
    change p (s (front f)) = p (s (back f))
    rw [hr p hp,hr p hp]
    have hu := hc f (hm f ha)
    rw [gap,color,if_neg (by rw [hf f ha hne]; decide)] at hu
    exact sub_eq_zero.mp hu

end
end WM.BinaryNear
