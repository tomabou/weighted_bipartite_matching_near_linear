import WeightedMatching.Reduction
import WeightedMatching.RAM.Each

/-! Remove parallel edges. A row-major address is the index of a
single bucket in the product of the two vertex ranges. Only buckets
actually mentioned by input edges are initialized, each by a write.
No instruction processes more than one bucket. -/
namespace WM

variable {W : Type}

def address (r : ℕ) (e : Edge W) := src e * r + dst e

def Simple (G : Instance W) : Prop := (G.edges.map (address G.r)).Nodup

namespace Parallel
open Machine

abbrev Buckets (W : Type) := Buffer (Edge W)

def seed (r : ℕ) (s : Buckets W) (e : Edge W) : Buckets W :=
  put s (address r e) e

variable [LinearOrder W]

def improve (r : ℕ) (s : Buckets W) (e : Edge W) : Buckets W :=
  if decide (wt e ≤ wt (s (address r e))) then seed r s e else s

/-- The reverse scan lets an earlier input edge win a tie. -/
def winners (r : ℕ) (E : Edges W) (s : Buckets W) :=
  E.reverse.foldl (improve r) (E.foldl (seed r) s)

def keep (r : ℕ) (s : Buckets W) (e : Edge W) : Bool :=
  decide (number (s (address r e)) = number e)

def reduced (r : ℕ) (E : Edges W) (s : Buckets W) := E.filter (keep r s)

def collapse (i : Input W) (s : Buckets W) :=
  let t := winners i.1.2 i.2 s
  (reduced i.1.2 i.2 t,t)

variable {G : Instance W} {s : Buckets W} {e a : Edge W} {E : Edges W} {r : ℕ}

omit [LinearOrder W] in
theorem address_eq (he : e ∈ G.edges) (ha : a ∈ G.edges) :
    address G.r e = address G.r a ↔ src e = src a ∧ dst e = dst a := by
  constructor
  · intro h
    have hl : src e = src a := by
      have h₁ : src e * G.r ≤ address G.r e := Nat.le_add_right _ _
      have h₂ : src a * G.r ≤ address G.r a := Nat.le_add_right _ _
      have hu (f : Edge W) (hf : f ∈ G.edges) : address G.r f < (src f+1)*G.r := by
        rw [address,Nat.succ_mul]
        exact Nat.add_lt_add_left (G.bounds _ hf).2 _
      rcases lt_trichotomy (src e) (src a) with h'|h'|h'
      · exact False.elim ((hu e he).not_ge ((Nat.mul_le_mul_right G.r h').trans (h₂.trans_eq h.symm)))
      · exact h'
      · exact False.elim ((hu a ha).not_ge ((Nat.mul_le_mul_right G.r h').trans (h₁.trans_eq h)))
    rw [address,address,hl] at h
    exact ⟨hl,Nat.add_left_cancel h⟩
  · rintro ⟨hl,hr⟩
    rw [address,address,hl,hr]

def Valid (G : Instance W) (s : Buckets W) :=
  ∀ e ∈ G.edges, s (address G.r e) ∈ G.edges ∧ address G.r (s (address G.r e)) = address G.r e

structure Minimal (G : Instance W) (s : Buckets W) : Prop where
  valid : Valid G s
  low : ∀ e ∈ G.edges, wt (s (address G.r e)) ≤ wt e

omit [LinearOrder W] in
theorem seeded (r : ℕ) (s : Buckets W) (he : e ∈ E) :
    E.foldl (seed r) s (address r e) ∈ E ∧
      address r (E.foldl (seed r) s (address r e)) = address r e := by
  induction E using List.reverseRecOn with
  | nil => contradiction
  | append_singleton E a ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,seed]
    by_cases hh : address r e = address r a
    · rw [hh,get_put]
      exact ⟨by simp,rfl⟩
    · rw [get_ne hh]
      have he' : e ∈ E := by
        rcases List.mem_append.mp he with hd|hd
        · exact hd
        · rw [List.mem_singleton.mp hd] at hh
          contradiction
      exact ⟨List.mem_append_left _ (ih he').1,(ih he').2⟩

theorem improve_valid (h : Valid G s) (he : e ∈ G.edges) :
    Valid G (improve G.r s e) := by
  unfold improve
  split
  · intro f hf
    unfold seed
    by_cases hh : address G.r f = address G.r e
    · rw [hh,get_put]
      exact ⟨he,rfl⟩
    · rw [get_ne hh]
      exact h f hf
  · exact h

theorem improve_le (s : Buckets W) (e f : Edge W) (r : ℕ) :
    wt (improve r s e (address r f)) ≤ wt (s (address r f)) := by
  simp only [improve,decide_eq_true_eq]
  split
  · unfold seed
    by_cases hh : address r f = address r e
    · rw [hh,get_put]; assumption
    · rw [get_ne hh]
  · exact le_rfl

theorem improve_self (s : Buckets W) (e : Edge W) (r : ℕ) :
    wt (improve r s e (address r e)) ≤ wt e := by
  simp only [improve,decide_eq_true_eq]
  split
  · simp [seed]
  · exact (lt_of_not_ge (by assumption)).le

theorem improve_all (h : Valid G s) (hE : E ⊆ G.edges) :
    let t := E.foldl (improve G.r) s
    Valid G t ∧ ∀ e ∈ E, wt (t (address G.r e)) ≤ wt e := by
  induction E using List.reverseRecOn with
  | nil => exact ⟨h,by simp⟩
  | append_singleton E a ih =>
    obtain ⟨hv,hl⟩ := ih (fun _ hx => hE (List.mem_append_left _ hx))
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨improve_valid hv (hE (by simp)),?_⟩
    intro e he
    rcases List.mem_append.mp he with he|he
    · exact (improve_le _ _ _ _).trans (hl e he)
    · rw [List.mem_singleton.mp he]
      exact improve_self _ _ _

theorem winners_minimal (G : Instance W) (s : Buckets W) :
    Minimal G (winners G.r G.edges s) := by
  have hs : Valid G (G.edges.foldl (seed G.r) s) := fun _ he => seeded G.r s he
  obtain ⟨hv,hl⟩ := improve_all hs (E := G.edges.reverse) (fun _ he => List.mem_reverse.mp he)
  exact ⟨hv,fun e he => hl e (List.mem_reverse.mpr he)⟩

end Parallel
end WM
