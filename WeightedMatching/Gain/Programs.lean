import WeightedMatching.Gain.Prefix
namespace WM.Gain.P
open Machine Machine.Code
noncomputable section

def step : Code ℝ Gain.step :=
  let two := (atom .oneI).binary (atom .oneI) .plusI
  let q := arg.fst.binary two .divI
  q.pair ((two.binary arg.snd .mulI).binary (arg.fst.binary (two.binary q .mulI) .minusI) .plusI)
def rev : Code ℝ (fun a : ℕ × ℕ => Gain.rev a.1 a.2) :=
  (times (A:=ℕ × ℕ) arg.fst (arg.snd.pair (atom .zeroI)) (arg.snd.seq step)).snd
def price : Code ℝ (fun a : ℕ × T × ℕ => Gain.price a.1 a.2.1 a.2.2) :=
  (arg.fst.pair (arg.snd.fst.pair ((arg.fst.pair arg.snd.snd).seq rev))).seq Trie.P.price
def put : Code ℝ (fun a : ℕ × T × ℕ × ℝ => Gain.put a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  (arg.fst.pair (arg.snd.fst.pair (((arg.fst.pair arg.snd.snd.fst).seq rev).pair
    arg.snd.snd.snd))).seq Trie.P.store
def pad : Code ℝ (fun a : ℕ × T => Gain.pad a.1 a.2) :=
  times arg.fst arg.snd (((atom .none).pair (arg.snd.pair (atom .empty))).unary .node)

theorem rev_time (n i : ℕ) : rev.time (n,i) ≤ 65*n+24 := by
  unfold rev snd; rw [time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (times_le _ _ _ _ 58 ?_) _) _)
  · scalar_time; omega
  · intro a; unfold step; scalar_time; omega
theorem price_time (n : ℕ) (t : T) (i : ℕ) :
    price.time (n,t,i) ≤ 216*n+100 := by
  have := rev_time n i
  have := Trie.P.price_time n t (Gain.rev n i)
  unfold price; scalar_time; omega
theorem put_time (n : ℕ) (t : T) (i : ℕ) (a : ℝ) :
    put.time (n,t,i,a) ≤ 296*n+180 := by
  have := rev_time n i
  have := Trie.P.store_time n t (Gain.rev n i) a
  unfold put; scalar_time; omega
theorem pad_time (k : ℕ) (t : T) : pad.time (k,t) ≤ 30*k+20 := by
  unfold pad; apply le_trans (times_le _ _ _ _ 23 ?_)
  · scalar_time; omega
  · intro a; scalar_time; omega

end
end WM.Gain.P
