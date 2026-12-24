import WeightedMatching.Trie.Path

/-! Radix map operations in the first-order language. Summaries are
computed by an explicit program, including on deletion. -/
namespace WM.Trie.P
open Machine Machine.Code
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {A : Type} {f : Join A}

def openCell : Code W (@Trie.openCell A) :=
  (arg.unary .parts).binary
    ((atom .none).pair ((atom .empty).pair (atom .empty))) .getD

def summary : Code W (@Trie.summary A) := openCell.fst
def left : Code W (@Trie.left A) := openCell.snd.fst
def right : Code W (@Trie.right A) := openCell.snd.snd

def even : Code W Trie.even := arg.binary ((arg.binary (nat 2) .divI).binary (nat 2) .mulI) .eqI

def step : Code W (@Trie.step A) :=
  (arg.snd.fst.seq even).extend
    ((branch arg.snd (arg.fst.fst.seq left) (arg.fst.fst.seq right)).pair
      ((arg.fst.snd.fst.binary (nat 2) .divI).pair
        ((arg.snd.pair (branch arg.snd (arg.fst.fst.seq right) (arg.fst.fst.seq left))).binary
          arg.fst.snd.snd .cons)))

def walk : Code W (fun x : ℕ × T A × ℕ => Trie.walk x.1 x.2.1 x.2.2) :=
  times (A := Trail A) arg.fst (arg.snd.fst.pair (arg.snd.snd.pair (atom .nil))) (arg.snd.seq step)

def get : Code W (fun x : ℕ × T A × ℕ => Trie.get x.1 x.2.1 x.2.2) :=
  (walk.fst.seq summary).castFun fun _ => walk_get _ _ _

def link (p : Code W f) : Code W (fun x : T A × T A => Trie.link f x.1 x.2) :=
  ((((arg.fst.seq summary).pair (arg.snd.seq summary)).seq p).pair arg).unary .node

def rise (p : Code W f) : Code W (fun x : T A × Crumb A => Trie.rise f x.1 x.2) :=
  branch arg.snd.fst ((arg.fst.pair arg.snd.snd).seq (link p))
    ((arg.snd.snd.pair arg.fst).seq (link p))

abbrev Request (A : Type) := ℕ × T A × ℕ × Option A

def set (p : Code W f) :
    Code W (fun x : Request A => Trie.set f x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  (scan (Γ := Request A) (A := Crumb A) (B := T A)
    ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq walk).snd.snd
    ((arg.snd.snd.snd.pair ((atom .empty).pair (atom .empty))).unary .node)
    (arg.snd.seq (rise p))).castFun (fun _ => walk_set _ _ _ _ _)

def first : Code W (@Trie.first A) := caseOpt arg.fst arg.snd (arg.snd.unary .some)
def write := set (W := W) (A := A) first

theorem open_time (t : T A) : openCell.time (W := W) t ≤ 12 := by
  unfold openCell; scalar_time; omega

theorem summary_time (t : T A) : summary.time (W := W) t ≤ 14 := by
  unfold summary; scalar_time; have := open_time (W := W) t; omega

theorem step_time (x : Trail A) : step.time (W := W) x ≤ 140 := by
  unfold step even left right
  scalar_time
  simp only [nat_time]
  have := open_time (W := W) x.1
  split <;> omega

theorem walk_time (n i : ℕ) (t : T A) : walk.time (W := W) (n,t,i) ≤ 151*n+25 := by
  unfold walk
  apply le_trans (times_le _ _ _ _ 144 ?_)
  · scalar_time; omega
  · intro a
    scalar_time; have := step_time (W := W) a; omega

theorem get_time (n i : ℕ) (t : T A) : get.time (W := W) (n,t,i) ≤ 151*n+42 := by
  unfold get
  rw [time_castFun]
  scalar_time
  have := walk_time (W := W) n i t
  have := summary_time (W := W) (Trie.walk n t i).1
  omega

theorem link_time (p : Code W f) {k : ℕ} (h : ∀ x, p.time x ≤ k) (l r : T A) :
    (link p).time (l,r) ≤ k+43 := by
  unfold link
  scalar_time
  have := summary_time (W := W) l
  have := summary_time (W := W) r
  have := h (Trie.summary l,Trie.summary r)
  omega

theorem rise_time (p : Code W f) {k : ℕ} (h : ∀ x, p.time x ≤ k) (t : T A) (a : Crumb A) :
    (rise p).time (t,a) ≤ k+59 := by
  unfold rise
  scalar_time
  have := link_time p h t a.2
  have := link_time p h a.2 t
  split <;> omega

theorem set_time (p : Code W f) {k : ℕ} (h : ∀ x, p.time x ≤ k) (n i : ℕ) (t : T A)
    (a : Option A) : (set p).time (n,t,i,a) ≤ (k+220)*n+65 := by
  unfold set
  rw [time_castFun]
  apply le_trans (scan_le _ _ _ _ (k+63) ?_)
  · scalar_time
    rw [walk_length]
    have := walk_time (W := W) n i t
    simp only [Nat.add_mul]
    omega
  · intro c _ b
    scalar_time; have := rise_time p h b c; omega

theorem first_time (x : Option A × Option A) : first.time (W := W) x ≤ 11 := by
  unfold first
  scalar_time; cases x.1 <;> simp only [Option.elim] <;> omega

theorem write_time (n i : ℕ) (t : T A) (a : Option A) :
    write.time (W := W) (n,t,i,a) ≤ 231*n+65 :=
  set_time first first_time n i t a

end WM.Trie.P
