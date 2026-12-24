import WeightedMatching.Block.Serve
namespace WM.Route.Block
open Cut Refine Finset Machine Machine.Code
open Repair (bitsOf)
noncomputable section

abbrev Input := (Param × Directory) × Board × ℕ
abbrev Queue := Board × List ℕ × List Notice
abbrev Result := Board × List Notice
abbrev Apply := (ℕ × Queue × ℕ) × (Packet ⊕ Split)
def push (u : Apply) : Queue :=
  let q := u.1.2.1
  let i := u.1.2.2
  u.2.elim (fun y => (replace u.1.1 q.1 i y,q.2.1.tail,q.2.2))
    fun v => (fork u.1.1 q.1 i v,i::q.1.1::q.2.1.tail,note q.1 i v::q.2.2)
def perform (g d : ℕ) (r : (Input × Queue) × ℕ) :=
  let p := r.1.1.1.1.1
  let x := get d p r.1.2.1 r.2
  push ((bitsOf p,r.1.2,r.2),serve g d (r.1.1.1,x))
def tick (g d : ℕ) (r : Input × Queue) : Queue ⊕ Result :=
  r.2.2.1.head?.elim (.inr (r.2.1,r.2.2.2)) fun i => .inl (perform g d (r,i))
def start (u : Block.Input) : Queue := (u.2.1,[u.2.2],[])
def fuel (u : Block.Input) := 2*2^bitsOf u.1.1.1+2
def run (g d : ℕ) (u : Block.Input) := iterate (fun q => tick g d (u,q)) (fuel u) (start u)
def solve (g d : ℕ) (u : Block.Input) : Result :=
  (run g d u).elim (fun a => (a.1,[])) (fun a => (a.1,a.2.reverse))

namespace P
def push : Code ℝ Block.push :=
  caseSum arg.snd
    (((arg.fst.fst.fst.pair (arg.fst.fst.snd.fst.fst.pair (arg.fst.fst.snd.snd.pair arg.snd))).seq
      replace).pair ((arg.fst.fst.snd.fst.snd.fst.unary .tail).pair arg.fst.fst.snd.fst.snd.snd))
    (let q := arg.fst.fst.snd.fst
     let i := arg.fst.fst.snd.snd
     let msg := i.pair (q.fst.fst.pair arg.snd.snd.snd)
     ((arg.fst.fst.fst.pair (q.fst.pair (i.pair arg.snd))).seq fork).pair
       ((i.binary (q.fst.fst.binary (q.snd.fst.unary .tail) .cons) .cons).pair
         (msg.binary q.snd.snd .cons)))
def perform (g d : ℕ) : Code ℝ (Block.perform g d) :=
  let p := arg.fst.fst.fst.fst.fst
  let x := (p.pair (arg.fst.snd.fst.pair arg.snd)).seq (get d)
  (((p.seq Repair.P.bitsOf).pair (arg.fst.snd.pair arg.snd)).pair
    ((arg.fst.fst.fst.pair x).seq (serve g d))).seq push
def tick (g d : ℕ) : Code ℝ (Block.tick g d) :=
  caseOpt (arg.snd.snd.fst.unary .head?) (arg.snd.fst.pair arg.snd.snd.snd).inr (perform g d).inl
def start : Code ℝ Block.start :=
  arg.snd.fst.pair ((arg.snd.snd.binary (atom .nil) .cons).pair (atom .nil))
def fuel : Code ℝ Block.fuel :=
  ((nat 2).binary ((arg.fst.fst.fst.seq Repair.P.bitsOf).seq Game.P.width) .mulI).binary (nat 2) .plusI
def run (g d : ℕ) : Code ℝ (Block.run g d) := loop fuel start (tick g d)
def solve (g d : ℕ) : Code ℝ (Block.solve g d) :=
  caseSum (run g d) (arg.snd.fst.pair (atom .nil)) (arg.snd.fst.pair arg.snd.snd.rev)

theorem push_left (n i : ℕ) (q : Queue) (y : Packet) :
    push.time ((n,q,i),.inl y) ≤ 231*n+250 := by
  have := replace_time n q.1 i y
  unfold push; scalar_time; simp only [Sum.elim_inl]; omega
theorem push_right (n i : ℕ) (q : Queue) (v : Split) :
    push.time ((n,q,i),.inr v) ≤ 462*n+550+250*(n+1)*v.2.1.length := by
  have := fork_time n q.1 i v
  unfold push; scalar_time; simp only [Sum.elim_inr]; omega
theorem tick_time (g d : ℕ) (u : Block.Input) (t : Board) (i : ℕ) (l : List ℕ) (r : List Notice) :
    let q := (t,i::l,r)
    let n := bitsOf u.1.1.1
    let x := (u.1,Block.get d u.1.1.1 t i)
    (tick g d).time (u,q) ≤ (serve g d).time x+push.time ((n,q,i),Block.serve g d x)+
      151*n+22*d+450 := by
  have := get_time d u.1.1.1 t i
  dsimp only [tick,perform,Repair.P.bitsOf]
  rw [time_caseOpt,List.head?_cons]; simp only [Option.elim_some]; scalar_time; omega
theorem last_time (g d : ℕ) (u : Block.Input) (t : Board) (r : List Notice) :
    (tick g d).time (u,t,[],r) ≤ 40 := by
  rw [tick,time_caseOpt,List.head?_nil]; simp only [Option.elim_none]; scalar_time; omega
theorem init_time (u : Block.Input) : fuel.time u+start.time u ≤ 22*bitsOf u.1.1.1+120 := by
  have := Game.P.width_time (bitsOf u.1.1.1)
  unfold fuel start Repair.P.bitsOf; scalar_time; rw [nat_time]; omega
end P

end
end WM.Route.Block
