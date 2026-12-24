import WeightedMatching.Priority.Queue
namespace WM.Priority.P
open Machine Machine.Code
open Node (Packet Params)
open Canopy (Stack)
noncomputable section

def offer : Code ℝ (fun a : ℕ × Packet => Priority.offer a.1 a.2) :=
  let d := arg.snd.seq Node.P.denom
  branch (d.binary (atom .zero) .le) (atom .none)
    ((arg.fst.pair ((arg.snd.seq Node.P.numerator).pair d)).unary .some)
def score : Code ℝ Priority.score :=
  branch (arg.snd.snd.binary (atom .zero) .le) (atom .zero)
    ((arg.snd.fst.seq absW).binary arg.snd.snd (.quotient (div_zero (G₀ := ℝ))))
def cmp : Code ℝ Priority.cmp := (arg.snd.seq score).binary (arg.fst.seq score) .le
def push : Code ℝ (fun a : Params × Queue × ℕ =>
    Priority.push a.1.1.1 a.1.1.2 a.1.2 a.2.1 a.2.2) :=
  let w := (arg.fst.pair arg.snd.snd).seq Node.P.inspect
  let v := (arg.snd.snd.pair w.fst).seq offer
  ((arg.fst.fst.fst.seq Atlas.P.next).pair (arg.snd.fst.pair (arg.snd.snd.pair v))).seq
    (Trie.P.set (Trie.P.better cmp))
def refresh : Code ℝ (fun a : Params × Queue × List ℕ =>
    Priority.refresh a.1.1.1 a.1.1.2 a.1.2 a.2.1 a.2.2) := push.traverse

theorem offer_time (u : ℕ) (p : Packet) : offer.time (u,p) ≤ 180 := by
  have := Node.P.numerator_time p; have := Node.P.denom_time p
  unfold offer; scalar_time; split <;> omega
theorem score_time (a : Bid) : score.time a ≤ 60 := by
  have := absW_time a.2.1; unfold score; scalar_time; split <;> omega
theorem cmp_time (a : Bid × Bid) : cmp.time a ≤ 135 := by
  have := score_time a.1; have := score_time a.2; unfold cmp; scalar_time; omega

theorem push_time {n h u : ℕ} (x : Stack) (t : Queue) (hu : u ∈ Atlas.grid h n) :
    push.time (((n,h),x),t,u) ≤ 4000*(n+h+1) := by
  have := Node.P.inspect_time n h x u hu
  have := offer_time u (Node.inspect n h x u).1
  have := Trie.P.replace_time cmp cmp_time (Atlas.next n) u t (Priority.offer u (Node.inspect n h x u).1)
  unfold push Atlas.P.next; scalar_time; rw [nat_time]; unfold Atlas.next at *; omega

theorem refresh_time {n h : ℕ} {l : List ℕ} (x : Stack) (t : Queue)
    (hl : Save.onList (Atlas.grid h n) l) :
    refresh.time (((n,h),x),t,l) ≤ 4020*(n+h+1)*l.length+12 := by
  induction l generalizing t with
  | nil => rw [refresh,traverse_nil]; omega
  | cons u l ih =>
    have := push_time x t (hl _ List.mem_cons_self)
    have := ih (Priority.push n h x t u) (fun _ hm => hl _ (List.mem_cons_of_mem _ hm))
    rw [refresh,traverse_cons,List.length_cons,Nat.mul_succ]; unfold refresh at *; simp only; omega

end
end WM.Priority.P
