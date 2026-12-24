import WeightedMatching.Scalar
import WeightedMatching.Robust.Jump

namespace WM.Robust
open Machine Machine.Code
noncomputable section
namespace P

def clipped : Code ℝ (fun x : ℝ × ℝ => Robust.clipped x.1 x.2) :=
  ((atom .one).pair (arg.fst.binary (arg.snd.seq absW) .times)).seq minW

def slope : Code ℝ (fun x : ℝ × ℝ => Robust.slope x.1 x.2) :=
  (arg.fst.pair ((atom .one).binary arg.snd (.quotient (div_zero (G₀ := ℝ))))).seq minW

def origin : Code ℝ (fun x : ℕ × ℝ × ℝ => Robust.origin x.1 x.2.1 x.2.2) :=
  ((arg.fst.seq powTwo).binary arg.snd.fst .times).extend
    ((((arg.fst.snd.snd.binary arg.snd .plus).pair ((two.binary arg.snd .times).pair
      (arg.fst.fst.binary (atom .oneI) .plusI))).seq Round.P.floorGrid).binary arg.snd .minus)

theorem clipped_time (a b : ℝ) : clipped.time (a,b) ≤ 38 := by
  have := absW_time b
  unfold clipped; scalar_time; rw [minW_time]; omega

theorem slope_time (a b : ℝ) : slope.time (a,b) ≤ 26 := by
  unfold slope; scalar_time; rw [minW_time]

theorem origin_time (n : ℕ) (L x : ℝ) : origin.time (n,L,x) ≤ 110*n+210 := by
  have hb := powTwo_time (W := ℝ) n
  have hg := Round.P.grid_time (x+2^n*L) (2*(2^n*L)) (n+1)
  unfold origin
  scalar_time
  rw [two_time]
  omega

end P
namespace Events.P

def delta : Code ℝ (fun x : ℝ × Row => Events.delta x.1 x.2) :=
  (branch (arg.snd.snd.snd.fst.binary arg.snd.snd.snd.snd .le)
    (((arg.snd.fst.pair (arg.snd.snd.fst.binary arg.fst .minus)).seq Robust.P.clipped).binary
      ((arg.snd.fst.pair arg.snd.snd.fst).seq Robust.P.clipped) .minus)
    (((arg.snd.fst.pair arg.snd.snd.fst).seq Robust.P.clipped).binary
      ((arg.snd.fst.pair (arg.snd.snd.fst.binary arg.fst .plus)).seq Robust.P.clipped) .minus)).castFun
      (fun x => by simp only [decide_eq_true_eq,Events.delta])

def point : Code ℝ (fun x : ℝ × ℝ × ℝ => Events.point x.1 x.2.1 x.2.2) :=
  (branch (arg.fst.binary arg.snd.fst .le) ((atom .zero).pair (atom .zero)) arg.snd).castFun
    (fun x => by simp [Events.point])

def points : Code ℝ (fun x : ℝ × Row => Events.points x.1 x.2) :=
  delta.extend (((arg.fst.fst.pair (arg.fst.snd.snd.snd.fst.pair arg.snd)).seq point).binary
    (((arg.fst.fst.pair (arg.fst.snd.snd.snd.snd.pair
      ((atom .zero).binary arg.snd .minus))).seq point).binary (atom .nil) .cons) .cons)

def total : Code ℝ (fun x : ℝ × List Row => Events.total x.1 x.2) :=
  arg.snd.flatMap ((arg.fst.fst.pair arg.snd).seq points)

def choose : Code ℝ (fun x : ℕ × ℝ × List Row => Events.choose x.1 x.2.1 x.2.2) :=
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.seq total))).seq best

theorem delta_time (L : ℝ) (x : Row) : delta.time (L,x) ≤ 155 := by
  have := Robust.P.clipped_time x.1 x.2.1
  have := Robust.P.clipped_time x.1 (x.2.1-L)
  have := Robust.P.clipped_time x.1 (x.2.1+L)
  unfold delta; rw [time_castFun]; scalar_time; split <;> omega

theorem points_time (L : ℝ) (x : Row) : points.time (L,x) ≤ 250 := by
  have := delta_time L x
  unfold points point
  simp only [time_castFun,arg,fst,snd,extend,binary,time_pair,time_seq,time_atom,WM.Machine.Op.steps,time_branch]
  split_ifs <;> omega

theorem total_time (L : ℝ) (xs : List Row) : total.time (L,xs) ≤ 390*xs.length+9 := by
  unfold total
  apply le_trans (flatMap_le _ _ _ 260 2 ?_)
  · scalar_time; omega
  · intro a _
    refine ⟨?_,le_rfl⟩
    have := points_time L a
    scalar_time; omega

theorem choose_time (n : ℕ) (L : ℝ) (xs : List Row) (h : 2*xs.length ≤ 2^n) :
    choose.time (n,L,xs) ≤ 1600*(n+1)*(xs.length+1) := by
  have hs := total_time L xs
  have ht := best_time n L (Events.total L xs) ((total_length _ _).trans_le h)
  rw [total_length] at ht
  unfold choose; scalar_time
  ring_nf at hs ht ⊢
  omega

end Events.P
end
end WM.Robust
