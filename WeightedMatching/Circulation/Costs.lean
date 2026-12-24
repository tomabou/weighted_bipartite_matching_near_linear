import WeightedMatching.Circulation.Control

namespace WM.Circ.Program
open Machine Machine.Code
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

theorem caps_t (n : ℕ) (C : Table) (e : Item W) : caps.time (n,C,e) ≤ 151*n+70 := by
  have := Trie.P.get_time (W := W) n (Circ.key e) C
  unfold caps; scalar_time; unfold key Circ.key at *; scalar_time; omega

theorem left_t (n : ℕ) (C : Table) (a : Arc W) : left.time (n,C,a) ≤ 151*n+107 := by
  have := caps_t n C a.1
  unfold left; scalar_time; split <;> omega

theorem send_t (n : ℕ) (C : Table) (a : Arc W) : send.time (n,C,a) ≤ 382*n+230 := by
  have := caps_t n C a.1
  have := Trie.P.write_time (W := W) n (Circ.key a.1) C
    (some (Circ.sendCap a.2 (Circ.caps n C a.1)))
  unfold send sendCap key
  unfold Circ.key Circ.sendCap at *
  scalar_time
  split_ifs at * <;> omega

theorem inc_t (n : ℕ) (C : Table) (e : Item W) : inc.time (n,C,e) ≤ 382*n+230 := by
  have := caps_t n C e
  have := Trie.P.write_time (W := W) n (Circ.key e) C
    (some ((Circ.caps n C e).1+1,(Circ.caps n C e).2+1))
  unfold inc; scalar_time; unfold key Circ.key at *; scalar_time; omega

theorem double_t (n : ℕ) (E : Graph W) (C : Table) :
    double.time (n,E,C) ≤ (382*n+250)*E.length+8 := by
  unfold double
  apply le_trans (scan_le _ _ _ _ (382*n+244) ?_)
  · scalar_time; rw [show 6+(382*n+244)=382*n+250 by omega]; omega
  · intro e _ T
    have := caps_t n C e
    have := Trie.P.write_time (W := W) n (Circ.key e) T
      (some (2*(Circ.caps n C e).1,2*(Circ.caps n C e).2))
    unfold key Circ.key at *
    scalar_time; simp only [nat_time]; omega

theorem lookup_t (R : Front) (i : ℕ) : lookup.time (W := W) (R,i) ≤ 35*R.length+6 := by
  unfold lookup
  apply le_trans (scan_le _ _ _ _ 29 ?_)
  · scalar_time; omega
  · intros; scalar_time; split <;> omega

theorem eligible_t (n : ℕ) (C : Table) (R : Front) (a : Arc W) :
    eligible.time (n,C,R,a) ≤ 151*n+70*R.length+220 := by
  have := lookup_t (W := W) R (Circ.tail a)
  have := lookup_t (W := W) R (Circ.head a)
  have := left_t n C a
  unfold eligible head tail
  unfold Circ.head Circ.tail at *
  scalar_time
  split_ifs at * <;> omega

theorem digit_t (j b : ℕ) : digit.time (W := W) (j,b) ≤ 52 := by
  unfold digit; scalar_time; simp only [nat_time]; omega

theorem val_t (n : ℕ) (p : Price W) (i : ℕ) : val.time (n,p,i) ≤ 151*n+46 := by
  have := Trie.P.get_time (W := W) n i p
  unfold val; scalar_time; omega

theorem red_t (n : ℕ) (p : Price W) (e : Item W) : red.time (n,p,e) ≤ 302*n+160 := by
  have := val_t n p e.1.2.1
  have := val_t n p e.1.2.2.1
  unfold red; scalar_time; omega

theorem gain_t (n : ℕ) (p : Price W) (a : Arc W) : gain.time (n,p,a) ≤ 302*n+210 := by
  have := red_t n p a.1
  unfold gain; scalar_time; split <;> omega

theorem shift_t (n : ℕ) (R : Front) (p : Price W) (d : W) :
    shift.time (n,R,p,d) ≤ (382*n+190)*R.length+14 := by
  unfold shift
  apply le_trans (scan_le _ _ _ _ (382*n+184) ?_)
  · scalar_time; rw [show 6+(382*n+184)=382*n+190 by omega]; omega
  · intro z _ T
    have := val_t n p z.1
    have := Trie.P.write_time (W := W) n z.1 T (some (Circ.val n p z.1-d))
    scalar_time; omega

theorem orient_t (n : ℕ) (p : Price W) (e : Item W) : orient.time (n,p,e) ≤ 302*n+171 := by
  have := red_t n p e
  unfold orient; scalar_time; omega

end WM.Circ.Program
