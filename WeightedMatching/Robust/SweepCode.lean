import WeightedMatching.Robust.Sweep

namespace WM.Robust.Events.P
open Machine Machine.Code
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def sort : Code W (fun x : ℕ × List (Event W) => Sorting.sort earlier x.1 x.2) :=
  Sorting.program (arg.fst.fst.binary arg.snd.fst .le)

def push : Code W (fun x : (W × List (Event W)) × Acc W × Event W => Events.push x.2.2 x.2.1) :=
  branch ((arg.snd.fst.fst.binary arg.snd.snd.fst .le).binary
    (((atom .zero).binary arg.snd.fst.snd.snd .le).unary .negB) .orB)
    (arg.snd.snd.fst.pair (arg.snd.fst.snd.fst.pair
      (arg.snd.snd.snd.binary arg.snd.fst.snd.snd .plus)))
    (arg.snd.snd.fst.pair arg.snd.snd)

def sweep : Code W (fun x : W × List (Event W) => Events.sweep x.1 x.2) :=
  backward arg.snd (arg.fst.pair (arg.fst.pair (atom .zero))) push

def best : Code W (fun x : ℕ × W × List (Event W) => Events.best x.1 x.2.1 x.2.2) :=
  (arg.snd.fst.pair (((atom .zero).pair (atom .zero)).binary
    ((arg.fst.pair arg.snd.snd).seq sort) .cons)).seq sweep.snd.fst

theorem sort_time (n : ℕ) (l : List (Event W)) :
    sort.time (n,l) ≤ 363*(n+1)*(l.length+1) :=
  Sorting.time _ (k := 13) (by intros; scalar_time; omega) n l

theorem sweep_time (L : W) (l : List (Event W)) :
    sweep.time (L,l) ≤ 115*l.length + 17 := by
  unfold sweep
  apply le_trans (backward_le _ _ _ _ 90 ?_)
  · scalar_time; omega
  · intros; unfold push; scalar_time; split <;> omega

omit [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] in
theorem sort_length {n : ℕ} {l : List (Event W)} (h : l.length ≤ 2^n) :
    (Sorting.sort earlier n l).length = l.length :=
  (Sorting.spec earlier (Sorting.byKey Prod.fst) h).1.length_eq

theorem best_time (n : ℕ) (L : W) (l : List (Event W)) (h : l.length ≤ 2^n) :
    best.time (n,L,l) ≤ 600*(n+1)*(l.length+1) := by
  have hs := sort_time n l
  have ht := sweep_time L ((0,0)::Sorting.sort earlier n l)
  rw [List.length_cons,sort_length h] at ht
  unfold best; scalar_time
  ring_nf at hs ht ⊢
  omega

end WM.Robust.Events.P
