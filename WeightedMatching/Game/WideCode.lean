import WeightedMatching.Game.Wide
namespace WM.Route.Game.P
open Machine Machine.Code
noncomputable section

def radius : Code ℝ Game.radius :=
  ((nat 3200).binary rounds .mulI).binary arg.fst.snd .mulI
def load : Code ℝ Game.load :=
  ((((nat (32*100)).binary radius .mulI).binary (atom .oneI) .plusI).binary arg.fst.snd .mulI)
def jump : Code ℝ Game.jump := ((nat 16).binary rounds .mulI).binary load .mulI
def child : Code ℝ Game.child :=
  arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.binary jump .divI))

def pieces : Code ℝ Game.pieces := (arg.snd.fst.seq width).seq (powI 2)
def groupSize : Code ℝ (fun y : Room => Game.groupSize y.1 y.2) :=
  (nat 2).binary ((arg.snd.seq nodes).len.binary
    ((nat 2).binary (arg.fst.snd.fst.seq width) .mulI) .divI) .mulI
def broad : Code ℝ (fun y : Room => Game.broad y.1 y.2) :=
  arg.snd.pair (arg.fst.snd.fst.pair
    (((((arg.fst.snd.fst.seq width).binary groupSize .mulI).pair (arg.snd.seq nodes)).seq splitAt).fst))

def close : Code ℝ (fun y : Certificate × Session => Game.close y.1.1 y.1.2 y.2) :=
  caseSum arg.snd
    ((arg.fst.fst.fst.pair (arg.snd.snd.append arg.fst.fst.snd)).inl)
    arg.snd.inr

variable {F : Finder}
def combine (p : Code ℝ F) :
    Code ℝ (fun y : (Env × Task) × Slice => Game.combine F y.1.1 y.1.2 y.2) :=
  ((arg.fst.snd.snd.snd.pair arg.snd.snd).pair
    ((((arg.fst.fst.seq child).pair arg.fst.snd.fst).pair arg.snd.fst).seq (meet p))).seq close

def wide (p : Code ℝ F) : Code ℝ (fun y : Env × Task => Game.wide F y.1 y.2) :=
  caseSum (arg.snd.seq partition) (combine p) arg.snd.inr

def bigTrial (p : Code ℝ F) : Code ℝ (Game.bigTrial F) :=
  (arg.fst.pair broad).seq (wide p)

def trial (p : Code ℝ F) : Code ℝ (Game.trial F) :=
  branch ((arg.snd.seq nodes).len.binary (arg.fst.seq pieces) .leI)
    (arg.snd.seq smallTrial) (bigTrial p)

theorem radius_time (x : Env) : radius.time x ≤ 13000 := by
  have := rounds_time x
  unfold radius
  simp only [arg,fst,snd,binary,nat_time,time_pair,time_seq,time_atom,WM.Machine.Op.steps]
  omega
theorem load_time (x : Env) : load.time x ≤ 26000 := by
  have := radius_time x
  unfold load
  simp only [arg,fst,snd,binary,nat_time,time_pair,time_seq,time_atom,WM.Machine.Op.steps]
  omega
theorem jump_time (x : Env) : jump.time x ≤ 26200 := by
  have := load_time x
  have := rounds_time x
  unfold jump
  simp only [binary,nat_time,time_pair,time_seq,time_atom,WM.Machine.Op.steps]
  omega
theorem child_time (x : Env) : child.time x ≤ 26230 := by
  have := jump_time x
  unfold child; scalar_time; omega

theorem pieces_time (x : Env) : pieces.time x ≤ 22*groups x+30 := by
  have := width_time (groups x)
  have := powI_time (W := ℝ) 2 (2^groups x)
  unfold pieces; scalar_time; unfold groups at *; omega

theorem size_time (x : Env) (a : Arena) :
    groupSize.time (x,a) ≤ 15*(Game.nodes a).length+22*groups x+65 := by
  have := width_time (groups x)
  have := len_le (arg.snd.seq nodes) (x,a)
  unfold groupSize nodes at *
  simp only [arg,snd,fst,time_seq,time_atom,WM.Machine.Op.steps,time_pair,binary,nat_time,groups] at *
  omega
theorem broad_time (x : Env) (a : Arena) :
    broad.time (x,a) ≤ 115*(Game.nodes a).length+44*groups x+155 := by
  have := width_time (groups x)
  have := size_time x a
  have := splitAt_time (W := ℝ) (Game.width x*Game.groupSize x a) (Game.nodes a)
  unfold broad nodes; scalar_time
  unfold Game.width groups at *
  omega

theorem close_time (c : Certificate) (r : Receipt) :
    close.time (c,.inl r) ≤ 38*r.2.length+45 := by
  have := append_le (W := ℝ) arg.snd.snd arg.fst.fst.snd ((c,(Sum.inl r : Session)),r)
  unfold close; simp only [arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps,time_pair,time_caseSum,time_inl,Sum.elim] at *
  omega
theorem close_cut (c : Certificate) (w : List ℕ) : close.time (c,.inr w) ≤ 10 := by
  unfold close; scalar_time; simp only [Sum.elim]; omega

end
end WM.Route.Game.P
