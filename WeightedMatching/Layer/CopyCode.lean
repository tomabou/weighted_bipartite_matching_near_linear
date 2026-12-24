import WeightedMatching.Layer.Copies
namespace WM.Layer.P
open Machine Machine.Code
noncomputable section
def low : Code ℝ (fun x : Scale × Maps × ℕ => Layer.low x.1 x.2.1 x.2.2) :=
  (arg.fst.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq Route.Refine.P.read
def high : Code ℝ (fun x : Scale × Maps × ℕ => Layer.high x.1 x.2.1 x.2.2) :=
  (arg.fst.fst.pair (arg.snd.fst.snd.pair low)).seq Route.Refine.P.read
def mult : Code ℝ (fun x : Scale × Arc => Layer.mult x.1 x.2) :=
  (arg.fst.snd.fst.pair (arg.snd.snd.binary arg.fst.snd.snd (.quotient (div_zero (G₀ := ℝ))))).seq floor
def keep : Code ℝ (fun x : Test × Arc => Layer.keep x.1 x.2) :=
  let left := arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.snd.seq lhs))
  let right := arg.fst.fst.pair (arg.fst.snd.fst.pair (arg.snd.seq rhs))
  let i := arg.fst.snd.snd
  let diff := ((left.seq low).binary (right.seq low) .eqI).unary .negB
  (diff.binary ((left.seq high).binary i .eqI) .andB).binary ((right.seq high).binary i .eqI) .andB
def outer : Code ℝ (fun x : Scale × Maps × Arc => Layer.outer x.1 x.2.1 x.2.2) :=
  let left := (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.seq lhs))).seq high
  let right := (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.seq rhs))).seq high
  branch (left.binary right .eqI) (atom .zeroI) ((arg.fst.pair arg.snd.snd).seq mult)
def amount : Code ℝ (fun x : Scale × Maps × List Arc => Layer.amount x.1 x.2.1 x.2.2) :=
  (arg.snd.snd.map ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq outer)).seq sumI
def tuple : Code ℝ (fun x : (Test × Arc) × ℕ => Layer.tuple x.1.1 x.1.2 x.2) :=
  let a := arg.fst.fst.fst
  let m := arg.fst.fst.snd.fst
  let left := (a.pair (m.pair (arg.fst.snd.seq lhs))).seq low
  let right := (a.pair (m.pair (arg.fst.snd.seq rhs))).seq low
  (((arg.fst.snd.seq idOf).binary (a.snd.fst.seq Route.Game.P.width) .mulI).binary
    arg.snd .plusI).pair (left.pair right)
def parallel : Code ℝ (fun x : Test × Arc => Layer.parallel x.1 x.2) :=
  (((arg.fst.fst.pair arg.snd).seq mult).seq range).map tuple
def expand : Code ℝ (fun x : Test × List Arc => Layer.expand x.1 x.2) :=
  (arg.snd.filter ((arg.fst.fst.pair arg.snd).seq keep)).flatMap ((arg.fst.fst.pair arg.snd).seq parallel)

theorem low_time (a : Scale) (m : Maps) (v : ℕ) : low.time (a,m,v) ≤ 151*a.1+70 := by
  have := Route.Refine.P.read_time a.1 m.1 v; unfold low; scalar_time; omega
theorem high_time (a : Scale) (m : Maps) (v : ℕ) : high.time (a,m,v) ≤ 302*a.1+140 := by
  have := low_time a m v
  have := Route.Refine.P.read_time a.1 m.2 (Layer.low a m v)
  unfold high; scalar_time; omega
theorem mult_time (a : Scale) (e : Arc) : mult.time (a,e) ≤ 110*a.2.1+145 := by
  have := floor_time a.2.1 (e.2/a.2.2)
  unfold mult; scalar_time; omega
theorem keep_time (a : Scale) (m : Maps) (i : ℕ) (e : Arc) :
    keep.time ((a,m,i),e) ≤ 1000*(a.1+1) := by
  have := low_time a m (L e)
  have := low_time a m (R e)
  have := high_time a m (L e)
  have := high_time a m (R e)
  unfold keep lhs rhs L R src dst at *; scalar_time; omega
theorem outer_time (a : Scale) (m : Maps) (e : Arc) :
    outer.time (a,m,e) ≤ 650*(a.1+a.2.1+1) := by
  have := high_time a m (L e)
  have := high_time a m (R e)
  have := mult_time a e
  unfold outer lhs rhs L R src dst at *; scalar_time; split <;> omega
theorem amount_time (a : Scale) (m : Maps) (l : List Arc) :
    amount.time (a,m,l) ≤ 800*(a.1+a.2.1+1)*l.length+25 := by
  rw [amount,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (map_le _ _ _ (680*(a.1+a.2.1+1)) ?_)
    (sumI_time _)) _)
  · scalar_time; rw [List.length_map]; ring_nf; omega
  · intro e _; have := outer_time a m e; scalar_time; omega
theorem tuple_time (a : Scale) (m : Maps) (i : ℕ) (e : Arc) (j : ℕ) :
    tuple.time (((a,m,i),e),j) ≤ 400*(a.1+a.2.1+1) := by
  have := Route.Game.P.width_time a.2.1
  have := low_time a m (L e)
  have := low_time a m (R e)
  unfold tuple lhs rhs idOf L R src dst at *; scalar_time; omega
theorem parallel_time (t : Test) (e : Arc) :
    parallel.time (t,e) ≤ 200*(t.1.2.1+1)+500*(t.1.1+t.1.2.1+1)*(Layer.parallel t e).length := by
  have := mult_time t.1 e
  have := range_time (W := ℝ) (Layer.mult t.1 e)
  apply le_trans (map_le _ _ _ _ (fun j _ => tuple_time t.1 t.2.1 t.2.2 e j))
  unfold Layer.parallel; scalar_time; rw [List.length_map,List.length_range]; ring_nf at *; omega
theorem expand_time (t : Test) (l : List Arc) :
    expand.time (t,l) ≤ 1500*(t.1.1+t.1.2.1+1)*(l.length+(Layer.expand t l).length+1) := by
  rw [expand]
  apply le_trans (flatMap_pay _ _ _ (220*(t.1.2.1+1)) (500*(t.1.1+t.1.2.1+1)) ?_)
  · apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
      (filter_le _ _ _ (1020*(t.1.1+1)) ?_)
      (Nat.mul_le_mul_left _ (List.length_filter_le _ _))) _) _)
    · unfold Layer.expand; scalar_time; ring_nf; omega
    · intro e _; have : keep.time (t,e) ≤ 1000*(t.1.1+1) := keep_time t.1 t.2.1 t.2.2 e; scalar_time; omega
  · intro e _; have := parallel_time t e; scalar_time; omega
end
end WM.Layer.P
