import WeightedMatching.Priority.Programs
import WeightedMatching.Flow.Transpose
namespace WM.Oracle
open Scale Lift
open Atlas (Chart Picture)
open Priority (Bid Queue)
open Node (denom numerator)
noncomputable section

/-- The coordinates remain implicit. A cut source is either the bottom
forest or one signed node in one layer. -/
abbrev Source := Option (ℕ × Bid)
abbrev Answer := ℝ × ℝ × ℝ × Source
abbrev Q := Query (Vec ℕ)
def label (g : Vec ℕ → ℝ) (q : Q) (u : Source) : Answer := (q.gamma,g q.d,q.J,u)
def prefer (s : Answer) (a : Bid) := decide (s.2.1*a.2.2 ≤ |a.2.1| * s.2.2.1)
def pick (t : Queue) (s : Answer) : Option Bid :=
  (Trie.summary t).elim none (fun a => if prefer s a then some a else none)
def answer (i : ℕ) (r : ℝ) (s : Answer) (o : Option Bid) : Answer :=
  (r+s.1,o.elim s.2 fun a => (|a.2.1|,a.2.2,some (i,a)))
def sign (a : Bid) := if decide (0≤a.2.1) then (1:ℝ) else 0-1
def orient (a : Bid) (d : Vec ℕ) := if 0≤a.2.1 then d else -d
def direction (T : Picture) (q : Q) (o : Option Bid) :=
  o.elim (T.up q.d) fun a => orient a (T.localDir a.1)
def result (T : Picture) (q : Q) (o : Option Bid) : Q :=
  ⟨T.liftPrice q.p,T.fixed+q.gamma,direction T q o,o.elim q.J (fun a => a.2.2)⟩
def beaten (C : Chart) (g j : ℝ) :=
  ∀ u ∈ C.nodes, 0<denom (C.packet u) → |numerator (C.packet u)| * j ≤ g * denom (C.packet u)
def Selected (C : Chart) (s : Answer) (o : Option Bid) :=
  match o with
  | none => beaten C s.2.1 s.2.2.1
  | some a => a.1 ∈ C.nodes ∧ a=Priority.bid C a.1 ∧ 0<a.2.2 ∧
      beaten C |a.2.1| a.2.2 ∧ s.2.1*a.2.2 ≤ |a.2.1| * s.2.2.1

variable {C : Chart} {t : Queue} {s : Answer} {o : Option Bid} {a : Bid}
theorem selected (ht : Priority.Valid C t) (hs : 0<s.2.2.1) :
    Selected C s (pick t s) := by
  rw [pick]
  cases he : Trie.summary t with
  | none =>
    intro u hu hp
    obtain ⟨b,hb,_⟩ := ht.optimal hu hp
    rw [he] at hb; contradiction
  | some a =>
    obtain ⟨hu,hp,ha⟩ := ht.mem he
    have hm : beaten C |a.2.1| a.2.2 := by
      intro v hv hd
      obtain ⟨c,hc,hv⟩ := ht.optimal hv hd
      rw [he] at hc; cases hc; exact hv
    simp only [Option.elim,prefer,decide_eq_true_eq]
    split
    · exact ⟨hu,ha,hp,hm,by assumption⟩
    · next hh =>
      intro v hv hd
      apply le_of_mul_le_mul_right _ hp
      calc
        _ = |numerator (C.packet v)| * a.2.2 * s.2.2.1 := by ring
        _ ≤ |a.2.1| * denom (C.packet v) * s.2.2.1 := mul_le_mul_of_nonneg_right (hm v hv hd) hs.le
        _ = |a.2.1| * s.2.2.1 * denom (C.packet v) := by ring
        _ ≤ s.2.1 * a.2.2 * denom (C.packet v) := mul_le_mul_of_nonneg_right (le_of_not_ge hh) hd.le
        _ = _ := by ring

theorem sign_eq (a : Bid) : sign a = if 0≤a.2.1 then 1 else -1 := by simp [sign]
theorem orient_eq (a : Bid) (d : Vec ℕ) (v : ℕ) : orient a d v=sign a * d v := by
  rw [orient,sign_eq]; split <;> simp
end
end WM.Oracle
