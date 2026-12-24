import WeightedMatching.Gate.Programs
import WeightedMatching.Tight.Programs
import WeightedMatching.Driver.Theorem

/-! An explicit uniform program. The unweighted search has already
produced a perfect matching. On inputs for which the numerical tests fail,
the small branch computes the entire tight subgraph. -/
namespace WM.Fast
open Machine Machine.Code
open Root (ListE Graph)
noncomputable section
abbrev Pair := Input ℝ × ListE
def level (i : Pair) := (Direct.params ℝ (i.1.2.length+(i.1.1.1+i.1.1.2))).1
def reduce (J : ℕ) (i : Pair) : ListE :=
  let L := level i
  if Gate.test J L then run J (L,i.1.1.2,i.2,i.1.2) else Tight.reduce i.1
def tests (J L : ℕ) := Gate.fee J L+300*2^L+500
def charge (J L : ℕ) :=
  if Gate.test J L then cost J L+setupFee J L+tests J L
  else 1200*(2^L+1)^3+tests J L

namespace P
def level : Code ℝ Fast.level :=
  ((arg.fst.snd.len.binary (arg.fst.fst.fst.binary arg.fst.fst.snd .plusI) .plusI).seq
    Direct.P.params).fst
def reduce (J : ℕ) : Code ℝ (Fast.reduce J) :=
  level.extend (branch (arg.snd.seq (Gate.P.test J))
    ((arg.snd.pair (arg.fst.fst.fst.snd.pair (arg.fst.snd.pair arg.fst.fst.snd))).seq
      (run J)) (arg.fst.fst.seq Tight.P.reduce))
def reducer (J : ℕ) : Cmd ℝ (σ:=Unit) (fun i s => (Fast.reduce J i,s)) :=
  .pure (reduce J)

theorem level_time (i : Pair) :
    level.time i≤290*(i.1.2.length+(i.1.1.1+i.1.1.2))+290 := by
  have := Direct.P.params_time (W:=ℝ) (i.1.2.length+(i.1.1.1+i.1.1.2))
  have hl := len_le (arg.fst.snd (Γ:=Pair) (W:=ℝ)) i
  unfold level; scalar_time; simp only [arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps] at hl; omega

theorem fast_time {J : ℕ} {i : Pair} (ht : Gate.test J (Fast.level i)=true) :
    (reduce J).time i+1 ≤ (run J).time (Fast.level i,i.1.1.2,i.2,i.1.2)+
      level.time i+(Gate.P.test J).time (Fast.level i)+90 := by
  unfold reduce; scalar_time; rw [if_pos ht]; omega
theorem small_time {J : ℕ} {i : Pair} (ht : Gate.test J (Fast.level i)=false) :
    (reduce J).time i+1 ≤ Tight.P.reduce.time i.1+level.time i+
      (Gate.P.test J).time (Fast.level i)+55 := by
  unfold reduce; scalar_time; rw [if_neg (by rw [ht]; decide)]; omega
end P

variable {J : ℕ} {G : Graph} {m : ListE}

theorem parameters (hp : Perfect G m) :
    let L := level (G.input,m)
    G.m+G.n≤2^L ∧ 2^L≤196608*(G.m+1) := by
  obtain ⟨hs,hg⟩ := Direct.params_spec ℝ (G.m+G.n)
  rw [← show (Direct.params ℝ (G.m+G.n)).1=level (G.input,m) from rfl]
  dsimp only
  rw [← hs.size]
  have := Driver.vertex_count hp
  have := hs.cap
  exact ⟨hg,by omega⟩

theorem spec (hj : 3≤J) (hs : Simple G) (hp : Perfect G m) :
    let i := (G.input,m)
    Reduced G (reduce J i) ∧ (P.reduce J).time i+1≤charge J (level i) := by
  let i := (G.input,m)
  let L := level i
  have hg : G.m+G.n≤2^L := (parameters hp).1
  have ht : P.level.time i≤290*2^L+290 :=
    (P.level_time i).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 290 hg) _)
  have hc := Gate.P.test_time J L
  change Reduced G (reduce J i) ∧ (P.reduce J).time i+1≤charge J L
  have hbudget : P.level.time i+(Gate.P.test J).time L+90≤tests J L := by
    unfold tests; generalize (2:ℕ)^L=N at *; omega
  cases h : Gate.test J L with
  | true =>
    obtain ⟨hr,hw⟩ := run_spec (Gate.safe hj h) hg hs hp
    constructor
    · exact (show reduce J i=run J (L,G.r,m,G.edges) from if_pos h).symm ▸ hr
    · apply (P.fast_time (i:=i) h).trans
      rw [charge,if_pos h,add_assoc,add_assoc]
      exact Nat.add_le_add hw (by dsimp only [L,i] at *; omega)
  | false =>
    have ha : G.m≤2^L := (Nat.le_add_right _ _).trans hg
    have hw := (Tight.P.reduce_time hp).trans
      (Nat.mul_le_mul_left 1200 (Nat.pow_le_pow_left (Nat.add_le_add_right ha 1) 3))
    have hn : ¬Gate.test J L=true := by rw [h]; decide
    constructor
    · exact (show reduce J i=Tight.reduce G.input from if_neg hn).symm ▸ Tight.correct hp
    · apply (P.small_time (i:=i) h).trans
      rw [charge,if_neg hn,add_assoc,add_assoc]
      exact Nat.add_le_add hw (by dsimp only [L,i] at *; omega)

end
end WM.Fast
