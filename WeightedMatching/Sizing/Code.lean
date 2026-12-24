import WeightedMatching.Sizing.Parameters
namespace WM.Sizing.P
open Machine Machine.Code Route
noncomputable section

def first (D : ℕ) : Code ℝ (Sizing.first D) :=
  (arg.fst.pair ((nat 8).binary arg.snd .mulI)).pair
    (((nat 5).binary (arg.snd.binary (nat D) .divI) .plusI).pair (atom .zeroI))
def fix (d : ℕ) : Code ℝ (fun x : Game.Env => (x.1,x.2.1,Game.jump x ^ (d+1))) :=
  arg.fst.pair (arg.snd.fst.pair (Game.P.jump.seq (powI (d+1))))
def env (D : ℕ) : Code ℝ (Sizing.env D) := (first D).seq (fix (height D))
def pad : Code ℝ Sizing.pad :=
  (nat 16384).binary ((arg.binary (atom .oneI) .plusI).seq (powI 3)) .mulI
def count (d : ℕ) : Code ℝ (fun x : Game.Env => 2^d*(4*Game.rate x)) :=
  ((nat d).seq Game.P.width).binary ((nat 4).binary arg.snd.snd .mulI) .mulI
def start (d : ℕ) : Code ℝ (Sizing.start d) :=
  let b := arg.snd.fst.seq Game.P.width
  let r := (arg.fst.snd.seq pad).binary b .mulI
  arg.pair ((r.pair ((((nat 4).binary r .mulI).binary arg.fst.snd .mulI).pair
      (atom .zeroI))).pair (((nat 4).binary (count d) .mulI).pair b))
def degree : (i : ℕ) → Code ℝ (fun p => Repair.degreeAt p i)
  | 0 => (nat 2).binary Repair.P.turns .mulI
  | i+1 => (arg.snd.snd.fst.binary (degree i) .mulI).binary (atom .oneI) .plusI
def room (d : ℕ) : Code ℝ (Sizing.room d) :=
  let r := arg.snd.fst.fst
  let z := (arg.snd.snd.fst.binary (degree d) .mulI).binary (nat 2) .plusI
  arg.fst.pair ((r.pair (arg.snd.fst.snd.fst.pair (((nat 2).binary r .mulI).binary z .mulI))).pair
    arg.snd.snd)
def law (D : ℕ) : Code ℝ (Sizing.law D) :=
  ((env D).seq (start (height D))).seq (room (height D))
def quality (d : ℕ) : Code ℝ (fun p => Repair.quality p d) :=
  (arg.fst.seq (count d)).binary
    ((Repair.P.turns.binary (nat d) .plusI).binary arg.snd.fst.snd.snd .mulI) .mulI
def config (d : ℕ) : Code ℝ (Sizing.config d) :=
  arg.snd.snd.snd.pair (arg.pair ((quality d).binary (atom .oneI) .plusI))
def family (D : ℕ) : Code ℝ (Sizing.family D) := (law D).seq (config (height D))

theorem first_time (D : ℕ) (a : Size) : (first D).time a ≤ 4*D+100 := by
  unfold first; scalar_time; simp only [nat_time]; omega
theorem env_time (D : ℕ) (a : Size) : (env D).time a ≤ 40*D+27000 := by
  have := first_time D a
  have := Game.P.jump_time (Sizing.first D a)
  unfold env fix height; scalar_time; rw [powI_time]; omega
theorem pad_time (k : ℕ) : pad.time k ≤ 66000 := by
  unfold pad; scalar_time; simp only [nat_time,powI_time]; decide
theorem count_time (d : ℕ) (x : Game.Env) : (count d).time x ≤ 26*d+50 := by
  have := Game.P.width_time d
  unfold count; scalar_time; simp only [nat_time]; omega
theorem start_time (d : ℕ) (x : Game.Env) :
    (start d).time x ≤ 26*d+66*x.2.1+133000 := by
  have := Game.P.width_time x.2.1
  have := pad_time x.1.2
  have := count_time d x
  unfold start; scalar_time; simp only [nat_time]; omega
theorem degree_time (i : ℕ) (p : Repair.Rule) : (degree i).time p ≤ 15*i+130 := by
  induction i with
  | zero =>
    have := Game.P.rounds_time p.1
    rw [degree]; unfold Repair.P.turns; scalar_time; rw [nat_time]; omega
  | succ i ih =>
    rw [degree]; scalar_time; omega
theorem room_time (d : ℕ) (p : Repair.Rule) : (room d).time p ≤ 15*d+240 := by
  have := degree_time d p
  unfold room; scalar_time; simp only [nat_time]; omega
theorem law_time (D : ℕ) (a : Size) : (law D).time a ≤ 400*D+66*a.2+161000 := by
  have := env_time D a
  have hs := start_time (height D) (Sizing.env D a)
  have := room_time (height D) (Sizing.start (height D) (Sizing.env D a))
  have ht : (Sizing.env D a).2.1 ≤ 5+a.2 := Nat.add_le_add_left (Nat.div_le_self _ _) _
  rw [law,time_seq,time_seq]
  unfold height at *
  omega
theorem config_time (d : ℕ) (p : Repair.Rule) : (config d).time p ≤ 30*d+220 := by
  have := count_time d p.1
  have := Game.P.rounds_time p.1
  unfold config quality Repair.P.turns; scalar_time; rw [nat_time]; omega
theorem family_time (D : ℕ) (a : Size) : (family D).time a ≤ 640*D+66*a.2+162000 := by
  have := law_time D a
  have := config_time (height D) (Sizing.law D a)
  rw [family,time_seq]; unfold height at *; omega

end
end WM.Sizing.P
