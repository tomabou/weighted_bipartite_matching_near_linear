import WeightedMatching.Repair.Scene
namespace WM.Route.Repair.P
open Machine Machine.Code Cut Tally
noncomputable section
abbrev Change := ℕ × Level × ℕ × ℕ
abbrev Edit := ℕ × Level × Edge
abbrev Split := ℕ × Level × List ℕ
abbrev Store := ℕ × Journal.Log × Source × Walks

def emptyLevel : Code ℝ Repair.emptyLevel := Journal.P.empty.pair arg
def plus : Code ℝ (fun x : Change => Repair.plus x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  arg.snd.fst.fst.pair ((arg.fst.pair (arg.snd.fst.snd.pair arg.snd.snd)).seq Tally.P.bump)
def addEdge : Code ℝ (fun x : Edit => Repair.addEdge x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq Journal.P.prep).pair arg.snd.fst.snd
def dropEdge : Code ℝ (fun x : Edit => Repair.dropEdge x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq Journal.P.withdraw).extend
    (arg.snd.fst.pair ((arg.fst.fst.pair (arg.fst.snd.fst.snd.pair arg.snd.snd)).seq Tally.P.accumulate))
def divide : Code ℝ (fun x : Split => Repair.divide x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair (arg.snd.fst.snd.pair arg.snd.snd)).seq Tally.P.partition).extend
    ((arg.fst.snd.fst.fst.pair arg.snd.fst).pair (arg.fst.snd.fst.fst.pair arg.snd.snd))
def deposit : Code ℝ (fun x : Store => Repair.deposit x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd)).seq Journal.P.store).pair
    ((arg.fst.pair (Tally.P.zero.pair arg.snd.snd.fst)).seq Tally.P.accumulate)
def bitsOf : Code ℝ Repair.bitsOf := arg.fst.fst.fst
def turns : Code ℝ Repair.turns := arg.fst.seq Game.P.rounds
def margin : Code ℝ Repair.margin := (nat 16).binary arg.snd.snd.fst .mulI
def law : Code ℝ Repair.law := arg.fst.fst
def width : Code ℝ Repair.width := law.seq bitsOf
def size : Code ℝ Repair.size := arg.snd.fst
def scale (i : ℕ) : Code ℝ (fun s : Scene => Repair.scale s i) :=
  let y := law.snd.snd.snd.seq (powI i)
  (branch (size.binary y .leI) size y).castFun fun x => by
    simp only [decide_eq_true_eq,Repair.scale,base,min_def]
def plan : Code ℝ Repair.plan :=
  let z := size.binary ((((nat 16).binary (law.seq turns) .mulI).binary (law.seq margin) .mulI)) .divI
  (law.snd.fst.fst.pair (law.snd.fst.snd.fst.pair z)).pair
    (arg.fst.snd.fst.pair (arg.fst.snd.snd.snd.pair ((width.pair arg.snd).seq Tally.P.keys)))

theorem plus_time (n : ℕ) (a : Level) (v i : ℕ) :
    plus.time (n,a,v,i) ≤ 550*(n+1) := by
  have := Tally.P.bump_time n a.2 v i
  unfold plus; scalar_time; omega
theorem add_time (n : ℕ) (a : Level) (e : Edge) :
    addEdge.time (n,a,e) ≤ 250*(n+1) := by
  have := Journal.P.prep_time n a.1 e
  unfold addEdge; scalar_time; omega
theorem divide_time (n : ℕ) (a : Level) (w : List ℕ) :
    divide.time (n,a,w) ≤ 920*(n+1)*w.length+100 := by
  have := Tally.P.partition_time n a.2 w
  unfold divide; scalar_time; omega
theorem drop_time {p : Rule} {V : Verts} {E : Edges} {m γ : Mass} {j g d : ℕ}
    {a : Level} {e : Edge}
    (h : Good p V E m γ j a) (hp : Rules p g d) (hj : j ≤ d) (he : e ∈ E) :
    dropEdge.time (Repair.bitsOf p,a,e) ≤ 2000*(Repair.bitsOf p+1)*(loadAt p d+1) := by
  obtain ⟨_,_,_,hh,_,hn⟩ := h
  have hi := hn.trans (hp.store hj)
  have hw := hh.withdraw_time hi he
  have := Tally.P.accumulate_time (Repair.bitsOf p) a.2 (Journal.withdraw (Repair.bitsOf p) a.1 e).2
  have := Nat.mul_le_mul_left (535*(Repair.bitsOf p+1)) (hh.paid hi he).2
  have := Nat.mul_le_mul_left (2000*(Repair.bitsOf p+1)) (Nat.add_le_add_right (load_mono p hj) 1)
  unfold dropEdge; scalar_time; ring_nf at *; omega
theorem deposit_time (n : ℕ) (a : Journal.Log) (q : Source) (y : Walks) :
    deposit.time (n,a,q,y) ≤ 600*(n+1)*(mass y+y.length+q.length+1) := by
  have := Journal.P.store_time n a y
  have := Tally.P.accumulate_time n Tally.zero q
  unfold deposit Tally.P.zero; scalar_time; ring_nf at *; omega

theorem margin_time (p : Rule) : margin.time p ≤ 80 := by
  unfold margin; scalar_time; rw [nat_time]; omega
theorem scale_time (i : ℕ) (s : Scene) : (scale i).time s ≤ 10*i+100 := by
  unfold scale law size
  rw [time_castFun]
  scalar_time; split <;> simp only [powI_time] <;> omega

theorem plan_time {s : Scene} {V : Verts} {E : Edges} {m : Mass} {g d : ℕ}
    (h : SceneOK s V E m g d) :
    plan.time s ≤ 1000*(Repair.width s+1)*(Repair.size s+1) := by
  have := margin_time (Repair.law s)
  have := Game.P.rounds_time (Repair.law s).1
  have := Tally.P.keys_time h.total.toValid
  unfold plan width bitsOf turns law size
  scalar_time; rw [nat_time]; unfold Repair.width Repair.bitsOf Repair.law Repair.size at *; ring_nf at *; omega

end
end WM.Route.Repair.P
