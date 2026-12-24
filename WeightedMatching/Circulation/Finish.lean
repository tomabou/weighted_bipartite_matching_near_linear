import WeightedMatching.Circulation.Grow

/-! The two ways to finish one symmetric unit increase. If the target
was reached, use its alternative to close a cycle. Otherwise the price
change makes the new edge tight and no flow change is necessary. -/
namespace WM.Circ
noncomputable section

variable {n : ℕ} {E : G} {C t : Table} {a b : A} {s : Search ℝ} {o : State ℝ}

structure Done (n : ℕ) (E : G) (C : Table) (a : A) (o : State ℝ) : Prop where
  cap : ∀ f ∈ E, total n o.1 f = total n C f + if f = a.1 then 2 else 0
  balance : ∀ z, flux n E o.1 z = flux n E C z
  dual : Dual n E o.1 o.2

theorem left_same (b : A) (h : caps n C b.1 = caps n t b.1) : left n C b = left n t b := by
  simp only [left,h]

theorem Inv.finish (h : Inv n E C a s) (hn : ¬known s.1 (tail a))
    (hd : ∀ b : A, b.1 ∈ E → eligible n C s.1 b → gain n s.2 b + gain n s.2 a ≤ 0) :
    Done n E C a (Circ.finish n C a s) := by
  have hz := gain_zero (b := a) ((h.gap_shift hn (gain n s.2 a)).trans (sub_self _))
  refine ⟨fun _ hf => total_inc h.fit h.mem hf C,flux_inc h.fit h.mem C,?_⟩
  intro b hb hl
  by_cases he : b.1 = a.1
  · exact (red_zero (b := b) (by rw [he]; exact hz)).le
  · apply h.dual_shift h.gap hd b hb
    change 0 < left n (inc n C a.1) b at hl
    rwa [left_same b ((inc_caps h.fit h.mem hb C).trans (if_neg he))] at hl

theorem Alt.dual (h : Alt n E C a s (tail a) t) (hd : Dual n E C s.2) : Dual n E t s.2 := by
  intro b hb hl
  by_cases he : caps n t b.1 = caps n C b.1
  · rw [left_same _ he] at hl
    exact hd _ hb hl
  · exact (red_zero (h.support _ hb he).2.2).le

theorem same_left (n : ℕ) (a : A) (t : Table) :
    left n (send n (inc n t a.1) a) a = left n t a := by
  simp only [left,send,inc,caps,Trie.lookup,Trie.get_set_self,Option.getD_some,sendCap]
  split <;> simp

theorem Inv.cycle (h : Inv n E C a s) (ht : lookup s.1 (tail a) = some t) :
    Done n E C a (send n (inc n t a.1) a,s.2) := by
  have hv := h.paths _ _ ht
  have hl := left_inc n t a
  have hd := hv.dual h.dual
  refine ⟨?_,?_,?_⟩
  · intro f hf
    rw [total_send h.fit h.mem hf hl,total_inc h.fit h.mem hf,hv.cap _ hf]
  · intro z
    rw [flux_send h.fit h.mem hl,flux_inc h.fit h.mem,hv.balance]
    ring
  · intro b hb hb'
    change 0 < left n (send n (inc n t a.1) a) b at hb'
    by_cases he : b.1 = a.1
    · by_cases hdir : b.2 = a.2
      · have heq := Prod.ext he hdir
        subst b
        rw [same_left] at hb'
        exact hd _ h.mem hb'
      · have hh : gain n s.2 b = -gain n s.2 a := by
          simp only [gain,he]
          cases ha : a.2 <;> cases hb : b.2 <;> simp_all only [not_true_eq_false,
            Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,zero_sub,neg_neg]
        rw [hh]
        exact neg_nonpos.mpr h.gap
    · have hc : caps n (send n (inc n t a.1) a) b.1 = caps n t b.1 := by
        rw [send_caps h.fit h.mem hb,if_neg he,inc_caps h.fit h.mem hb,if_neg he]
      rw [left_same _ hc] at hb'
      exact hd _ hb hb'

end
end WM.Circ
