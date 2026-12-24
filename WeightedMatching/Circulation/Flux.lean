import WeightedMatching.Circulation.Table

/-! The difference of the two residual capacities is twice the signed
flow. Conservation can be expressed against arbitrary vertex prices. -/
namespace WM.Circ
open Scale
noncomputable section

abbrev I := Item ℝ
abbrev A := Arc ℝ
abbrev G := Graph ℝ
abbrev P := Price ℝ

def amount (n : ℕ) (C : Table) (e : I) :=
  ((caps n C e).2:ℝ) - (caps n C e).1

def total (n : ℕ) (C : Table) (e : I) := (caps n C e).1 + (caps n C e).2

def D : Tree.Ends I ℕ := ⟨fun e => src e.1,fun e => dst e.1⟩

def flux (n : ℕ) (E : G) (C : Table) (z : Vec ℕ) := dot E.toFinset (amount n C) (D.B z)

def Dual (n : ℕ) (E : G) (C : Table) (p : P) :=
  ∀ a : A, a.1 ∈ E → 0 < left n C a → gain n p a ≤ 0

structure Correct (n : ℕ) (E : G) (s : State ℝ) (B : I → ℕ) : Prop where
  cap : ∀ e ∈ E, total n s.1 e = 2*B e
  balance : ∀ z, flux n E s.1 z = 0
  dual : Dual n E s.1 s.2

variable {n : ℕ} {E : G} {C : Table} {a : A} {e f : I}

def delta (a : A) (f : I) : ℝ := if f = a.1 then if a.2 then 2 else -2 else 0

theorem inc_caps (h : Fit n E) (he : e ∈ E) (hf : f ∈ E) (C : Table) :
    caps n (inc n C e) f =
      if f = e then ((caps n C e).1+1,(caps n C e).2+1) else caps n C f :=
  caps_set h he hf _ _

theorem amount_inc (h : Fit n E) (he : e ∈ E) (hf : f ∈ E) (C : Table) :
    amount n (inc n C e) f = amount n C f := by
  rw [amount,inc_caps h he hf]
  split
  · subst f; simp [amount]
  · rfl

theorem total_inc (h : Fit n E) (he : e ∈ E) (hf : f ∈ E) (C : Table) :
    total n (inc n C e) f = total n C f + if f = e then 2 else 0 := by
  rw [total,inc_caps h he hf]
  split
  · subst f; unfold total; omega
  · rw [add_zero]; rfl

theorem left_inc (n : ℕ) (C : Table) (a : A) : 0 < left n (inc n C a.1) a := by
  simp only [left,inc,caps,Trie.lookup,Trie.get_set_self,Option.getD_some]
  split <;> omega

theorem send_caps (h : Fit n E) (ha : a.1 ∈ E) (hf : f ∈ E) (C : Table) :
    caps n (send n C a) f =
      if f = a.1 then sendCap a.2 (caps n C a.1) else caps n C f :=
  caps_set h ha hf _ _

theorem amount_send (h : Fit n E) (ha : a.1 ∈ E) (hf : f ∈ E) (hl : 0 < left n C a) :
    amount n (send n C a) f = amount n C f + delta a f := by
  rw [amount,send_caps h ha hf,delta]
  by_cases hn : f = a.1
  · subst f
    rw [if_pos rfl,if_pos rfl,amount]
    unfold sendCap
    unfold left at hl
    split <;> rename_i h' <;> simp only [h',if_pos,Bool.false_eq_true,if_false] at hl ⊢
    · rw [Nat.cast_sub hl,Nat.cast_add,Nat.cast_one]; ring
    · rw [Nat.cast_sub hl,Nat.cast_add,Nat.cast_one]; ring
  · rw [if_neg hn,if_neg hn,add_zero]; rfl

theorem total_send (h : Fit n E) (ha : a.1 ∈ E) (hf : f ∈ E) (hl : 0 < left n C a) :
    total n (send n C a) f = total n C f := by
  rw [total,send_caps h ha hf]
  split
  · subst f
    unfold total sendCap
    unfold left at hl
    split at hl <;> rename_i h' <;> simp only [h',if_pos,Bool.false_eq_true,if_false] <;> omega
  · rfl

theorem flux_inc (h : Fit n E) (he : e ∈ E) (C : Table) (z : Vec ℕ) :
    flux n E (inc n C e) z = flux n E C z :=
  by unfold flux dot; exact Finset.sum_congr rfl fun _ hf => by rw [amount_inc h he (List.mem_toFinset.mp hf)]

theorem flux_send (h : Fit n E) (ha : a.1 ∈ E) (hl : 0 < left n C a) (z : Vec ℕ) :
    flux n E (send n C a) z = flux n E C z + 2*(z (tail a)-z (head a)) := by
  have hd : dot E.toFinset (delta a) (D.B z) = 2*(z (tail a)-z (head a)) := by
    simp only [dot,delta,ite_mul,zero_mul,Finset.sum_ite_eq',if_pos (List.mem_toFinset.mpr ha),
      Tree.Ends.B,D,tail,head]
    split <;> ring
  rw [← hd,flux,flux,dot,dot,dot,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ hf => by rw [amount_send h ha (List.mem_toFinset.mp hf) hl,add_mul]

theorem flux_double (h : Fit n E) (C : Table) (z : Vec ℕ) :
    flux n E (double n E C) z = 2*flux n E C z := by
  rw [flux,flux,dot,dot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [amount,caps_double h (List.mem_toFinset.mp he),Nat.cast_mul,Nat.cast_ofNat]
  ring

end
end WM.Circ
