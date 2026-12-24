import WeightedMatching.Circulation.Costs

namespace WM.Circ.Program
open Machine Machine.Code
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

theorem prefer_t (n : ℕ) (C : Table) (s : Search W) (o : Option (Arc W)) (a : Arc W) :
    prefer.time (n,C,s,o,a) ≤ 755*n+70*s.1.length+800 := by
  have := eligible_t n C s.1 a
  have := gain_t n s.2 a
  unfold prefer; scalar_time
  cases o with
  | none => simp only [Option.elim]; split <;> omega
  | some b =>
    simp only [Option.elim]
    have := gain_t n s.2 b
    split_ifs <;> omega

theorem best_t (n : ℕ) (E : Graph W) (C : Table) (s : Search W) :
    best.time (n,E,C,s) ≤ (1510*n+140*s.1.length+1700)*E.length+8 := by
  unfold best
  apply le_trans (scan_le _ _ _ _ (1510*n+140*s.1.length+1694) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro e _ o
    have := prefer_t n C s o (e,true)
    have := prefer_t n C s (Circ.prefer n C s o (e,true)) (e,false)
    scalar_time; omega

theorem finish_t (n : ℕ) (C : Table) (a : Arc W) (s : Search W) :
    finish.time (n,C,a,s) ≤ (382*n+190)*s.1.length+684*n+560 := by
  have := inc_t n C a.1
  have := gain_t n s.2 a
  have := shift_t n s.1 s.2 (Circ.gain n s.2 a)
  unfold finish; scalar_time; omega

theorem head_t (a : Arc W) : head.time a ≤ 15 := by
  unfold head; scalar_time; split <;> omega

theorem tail_t (a : Arc W) : tail.time a ≤ 15 := by
  unfold tail; scalar_time; split <;> omega

theorem extend_t (n : ℕ) (s : Search W) (a : Arc W) :
    extendS.time (n,s,a) ≤ (382*n+225)*s.1.length+684*n+645 := by
  have := gain_t n s.2 a
  have := shift_t n s.1 s.2 (0-Circ.gain n s.2 a)
  have := head_t a
  have := tail_t a
  have := lookup_t (W := W) s.1 (Circ.tail a)
  have := send_t n ((Circ.lookup s.1 (Circ.tail a)).getD BinaryCell.empty) a
  unfold extendS; scalar_time; simp only [Nat.add_mul] at *; omega

theorem test_t (n : ℕ) (C : Table) (a : Arc W) (s : Search W) (b : Arc W) :
    test.time ((n,C,a,s),b) ≤ (382*n+225)*s.1.length+1288*n+1160 := by
  have := gain_t n s.2 a
  have := gain_t n s.2 b
  have := finish_t n C a s
  have := extend_t n s b
  unfold test; scalar_time; simp only [Nat.add_mul] at *; split <;> omega

theorem phase_t (I : Work W) (s : Search W) : phase.time (I,s) ≤ 29 := by
  unfold phase; scalar_time; omega

def pass (n a r : ℕ) :=
  (1510*n+140*r+1700)*a + (382*n+260)*r + 1288*n+1300

theorem step_t (n : ℕ) (E : Graph W) (C : Table) (a : Arc W) (s : Search W) :
    step.time ((n,E,C,a),s) ≤ pass n E.length s.1.length := by
  have := phase_t (n,E,C,a) s
  have := tail_t a
  have := lookup_t (W := W) s.1 (Circ.tail a)
  unfold step pass; scalar_time
  cases Circ.lookup s.1 (Circ.tail a) with
  | some t =>
    simp only [Option.elim]
    have := inc_t n t a.1
    have := send_t n (Circ.inc n t a.1) a
    simp only [Nat.add_mul] at *
    omega
  | none =>
    have := best_t n E C s
    simp only [Option.elim,phase]
    cases Circ.best n E C s with
    | none =>
      have := finish_t n C a s
      simp only
      unfold phase at *
      simp only [Nat.add_mul] at *
      omega
    | some b =>
      have := test_t n C a s b
      simp only
      unfold phase at *
      simp only [Nat.add_mul] at *
      omega

end WM.Circ.Program
