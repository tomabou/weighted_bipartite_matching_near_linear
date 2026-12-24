import WeightedMatching.Gate.Tests
namespace WM.Gate
open Machine Machine.Code Chain
open Route.Game.P (width width_time)
noncomputable section

def fee (J L : ℕ) :=
  (levels+1)*(800000*(depth J+1)^2+1000*(L+J*levels+10))+
    4000*(depth J+L+ports J+levels+1)

namespace P
def protect (D : ℕ) : Code ℝ (Gate.protect D) :=
  let c := (atom .oneI).binary ((nat 2).binary ((nat 8).binary arg.snd .mulI) .mulI) .plusI
  (nat 2).binary (((nat 3).binary c .mulI).binary (Sizing.P.loss D) .mulI) .mulI

def combine : Code ℝ (fun a : ℕ × ℕ × ℕ => Chain.combine a.1 a.2.1 a.2.2) :=
  let u := arg.fst
  let v := arg.snd.fst
  let m := ((nat 2).binary u .mulI).binary ((atom .oneI).binary v .plusI) .mulI
  (v.binary ((nat 3).binary u .mulI) .plusI).binary
    (arg.snd.snd.binary ((atom .oneI).binary m .plusI) .mulI) .plusI
def allowed (D J r : ℕ) : Code ℝ (fun a : Request =>
    decide (capacity D J r a≤Ruler.size a.1.2^2)) :=
  (Chain.P.capacity D J r).binary ((arg.fst.snd.seq width).seq (powI 2)) .leI
def check (D J : ℕ) : (r : ℕ) → Code ℝ (Gate.check D J r)
  | 0 => arg.snd.fst.pair (atom (.flag true))
  | r+1 =>
    ((Chain.P.smaller D J r).seq (check D J r)).extend
      ((((arg.fst.fst.seq (Ruler.P.loss D)).pair
        ((arg.fst.fst.seq (protect D)).pair arg.snd.fst)).seq combine).pair
        ((arg.fst.seq (allowed D J r)).binary arg.snd.snd .andB))
def probe (J : ℕ) : Code ℝ (fun L => Gate.check (depth J) J levels (req (top J L))) :=
  ((Fast.P.n.pair arg).pair (width.pair (atom .zeroI))).seq (check (depth J) J levels)

def select : Code ℝ Gate.select :=
  let a := arg.fst.fst.binary arg.snd.fst.fst .leI
  let b := arg.fst.snd.fst.binary arg.snd.fst.snd .leI
  let c := arg.fst.snd.snd.binary arg.snd.fst.snd .leI
  let d := arg.snd.snd.fst.binary arg.fst.snd.snd .leI
  (((a.binary b .andB).binary c .andB).binary d .andB).binary arg.snd.snd.snd .andB
def assess (J : ℕ) : Code ℝ (fun a : ℕ × ℕ × Bool => Gate.assess J a.1 a.2) :=
  let v := (nat (5*depth J)).pair
    (((nat 5).binary ((nat (ports J)).seq (powI levels)) .mulI).pair (arg.fst.seq (Fast.P.K J)))
  (v.pair ((arg.fst.pair (arg.fst.seq width)).pair arg.snd)).seq select

/-- Test the first necessary inequality before building any of the
large quantities used by the other tests. The remaining code is
executed only on the successful branch. -/
def cutoff (J : ℕ) : Code ℝ (fun L : ℕ => decide (5*depth J≤L)) :=
  ((nat 5).binary ((nat J).binary (nat levels) .mulI) .mulI).binary arg .leI

def test (J : ℕ) : Code ℝ (Gate.test J) :=
  (branch (cutoff J) ((probe J).extend (assess J)) (atom (.flag false))).castFun (by
    intro L
    by_cases h : 5*depth J ≤ L
    · simp only [h,decide_true,if_true,Gate.test]
    · simp [h,Gate.test,Gate.assess,Gate.select])

theorem protect_time (D : ℕ) (x : ℕ × ℕ) :
    (protect D).time x≤200000*(D+1)^2+66*x.2+100 := by
  have := Sizing.P.loss_time D x
  unfold protect; scalar_time; simp only [nat_time]; omega
theorem combine_time (x : ℕ × ℕ × ℕ) : combine.time x≤110 := by
  unfold combine; scalar_time; simp only [nat_time]; decide
theorem allowed_time (D J r : ℕ) (a : Request) :
    (allowed D J r).time a ≤ 70*(D+a.1.2+J*r+10) := by
  have := width_time a.1.2
  have := Chain.P.length_time D J r a
  unfold allowed Chain.P.capacity; scalar_time; simp only [nat_time,powI_time]; omega

theorem check_time (D J r : ℕ) (a : Request) :
    (check D J r).time a ≤ (r+1)*(800000*(D+1)^2+1000*(a.1.2+J*r+10)) := by
  induction r generalizing a with
  | zero =>
    rw [check]; scalar_time; ring_nf; omega
  | succ r ih =>
    have := ih (smaller D J r a)
    have := Chain.P.smaller_time D J r a
    have := Ruler.P.loss_time D a.1
    have := protect_time D a.1
    have := combine_time (Ruler.loss D a.1,Gate.protect D a.1,
        (Gate.check D J r (smaller D J r a)).1)
    have := allowed_time D J r a
    rw [check]; scalar_time
    simp only [smaller] at *; ring_nf at *; omega

theorem probe_time (J L : ℕ) :
    (probe J).time L≤(levels+1)*(800000*(depth J+1)^2+1000*(L+J*levels+10))+22*L+550 := by
  have hh := check_time (depth J) J levels ((n L,L),2^L,0)
  have := Fast.P.n_time L; have := width_time L
  unfold probe; scalar_time; dsimp only at hh; omega
theorem cutoff_time (J L : ℕ) : (cutoff J).time L ≤ 4*J+4*levels+40 := by
  unfold cutoff; scalar_time; simp only [nat_time]; omega

theorem test_time (J L : ℕ) : (test J).time L ≤ fee J L := by
  have hj : J≤depth J := by unfold depth levels; omega
  have hc := cutoff_time J L
  rw [test,time_castFun,time_branch]
  split
  · have := Fast.P.K_time J L
    have := width_time L; have := probe_time J L
    unfold assess select fee
    scalar_time; simp only [nat_time,powI_time]; omega
  · unfold fee
    rw [time_atom]
    simp only [Op.steps]
    omega
end P

theorem fee_bound (J : ℕ) : Growth.Bound (depth J) 0 (fee J) := by
  have hl := Growth.Bound.log (depth J)
  have ha := ((((hl.plus (J*levels)).plus 10).times 1000).bump
    (800000*(depth J+1)^2)).times (levels+1)
  have hb := ((((hl.bump (depth J)).plus (ports J)).plus levels).plus 1).times 4000
  exact ha.add hb

end
end WM.Gate
