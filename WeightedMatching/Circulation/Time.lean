import WeightedMatching.Circulation.SearchCost
import WeightedMatching.Circulation.Pricing
import WeightedMatching.History

namespace WM.Circ.Program
open Machine Machine.Code
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

omit [One W] [Mul W] [Div W] [Add W] in
theorem advance_len (I : Work W) (s t : Search W) (he : Circ.step I s = .inl t) :
    t.1.length = s.1.length+1 := by
  unfold Circ.step at he
  dsimp only at he
  cases hx : Circ.lookup s.1 (Circ.tail I.2.2.2) <;> rw [hx] at he <;> simp only [Option.elim] at he
  · cases hb : Circ.best I.1 I.2.1 I.2.2.1 s <;> rw [hb] at he <;> simp only at he
    · contradiction
    · split at he
      · contradiction
      · rw [← Sum.inl.inj he]; rfl
  · contradiction

def search (n a : ℕ) := (pass n a (2*a+1)+50)*(2*a+1) + 302*n+16*a+300

theorem raise_t (n : ℕ) (E : Graph W) (s : State W) (e : Item W) :
    raise.time (n,E,s,e) ≤ search n E.length := by
  let a := Circ.orient n s.2 e
  have := orient_t n s.2 e
  have := head_t a
  have := len_le (arg.fst.snd.fst (Γ := Grow W × Arc W) (W := W)) ((n,E,s,e),a)
  unfold raise search
  rw [Code.extend,time_seq,time_caseSum]
  apply le_trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right
      (loop_inv _ _ _ _ (pass n E.length (2*E.length+1)+44)
        (fun j t => t.1.length = j+1) rfl ?_) _) _) _) _)
  · scalar_time
    simp only [nat_time]
    generalize iterate _ _ _ = z
    cases z <;> simp only [Sum.elim] <;> simp only [arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps,a,Nat.add_mul] at * <;> omega
  · intro j hj t ht
    constructor
    · have h := step_t n E s.1 a t
      have hh : pass n E.length t.1.length ≤ pass n E.length (2*E.length+1) := by
        unfold pass
        have : t.1.length ≤ 2*E.length+1 := by change j < 2*E.length+1 at hj; omega
        gcongr
      have ht' := h.trans hh
      scalar_time
      dsimp only [a] at *
      omega
    · intro v he
      exact (advance_len _ _ _ he).trans (by rw [ht])

def digitBound (n a : ℕ) := (search n a+100)*a+(382*n+250)*a+90

theorem tick_t (n : ℕ) (E : Graph W) (j : ℕ) (s : State W) :
    tick.time (n,E,j,s) ≤ digitBound n E.length := by
  have h := double_t n E s.1
  unfold tick digitBound
  rw [Code.extend,time_seq,time_pair (arg.snd (W := W))]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_left (scan_le _ _ _ _ (search n E.length+94) ?_) _) _) _) _)
  · scalar_time
    rw [show 6+(search n E.length+94)=search n E.length+100 by omega]
    simp only [nat_time]; omega
  · intro e _ t
    have := digit_t (W := W) (j/2) e.2
    have := raise_t n E t e
    scalar_time; split <;> omega

theorem power_t (n : ℕ) : power.time (W := W) n ≤ 26*n+11 := by
  unfold power
  rw [time_castFun]
  apply le_trans (times_le _ _ _ _ 19 ?_)
  · scalar_time; omega
  · intro t; scalar_time; simp only [nat_time]; omega

def timeBound (n a : ℕ) := (digitBound n a+50)*n+40

theorem run_t (n : ℕ) (E : Graph W) : run.time (n,E) ≤ timeBound n E.length := by
  unfold run timeBound
  rw [snd,time_seq]
  have := power_t (W := W) n
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (times_le _ _ _ _ (digitBound n E.length+17) ?_) _) _)
  · scalar_time; simp only [Nat.add_mul]; omega
  · rintro ⟨j,t⟩; have := tick_t n E j t; scalar_time; omega

end WM.Circ.Program

namespace WM.Circ
open Machine Expansion

theorem Program.polynomial (n a : ℕ) :
    timeBound n a ≤ 24000 * (n+1)^2 * (a+1)^4 := by
  unfold timeBound digitBound search pass
  ring_nf
  omega

end WM.Circ
