import WeightedMatching.Pricing.Aggregate
namespace WM.Pricing.P
open Machine Machine.Code Trie
noncomputable section

def key : Code ℝ (fun x : ℕ × Arc => Pricing.key x.1 x.2) :=
  (arg.snd.snd.fst.binary (arg.fst.seq Circ.Program.power) .mulI).binary arg.snd.snd.snd.fst .plusI

def bits : Code ℝ (fun n : ℕ => n+n) := arg.binary arg .plusI

def bins : Code ℝ (fun x : ℕ × Arcs => Pricing.bins x.1 x.2) :=
  backward arg.snd (atom .empty)
    ((((arg.fst.fst.seq bits).pair (arg.snd.fst.pair
      ((arg.fst.fst.pair arg.snd.snd).seq key))).pair arg.snd.snd).seq Trie.P.add)

def push : Code ℝ (fun x : (ℕ × Arcs) × Seen Arc × Arc =>
    Trie.push (x.1.1+x.1.1) (Pricing.key x.1.1) x.2.2 x.2.1) :=
  let i := (arg.fst.fst.pair arg.snd.snd).seq key
  let n := arg.fst.fst.seq bits
  branch (((n.pair (arg.snd.fst.fst.pair i)).seq Trie.P.get).unary .present)
    arg.snd.fst
    (((n.pair (arg.snd.fst.fst.pair (i.pair ((atom (.flag true)).unary .some)))).seq
      Trie.P.write).pair (arg.snd.snd.binary arg.snd.fst.snd .cons))

def reps : Code ℝ (fun x : ℕ × Arcs => Pricing.reps x.1 x.2) :=
  (backward arg.snd ((atom .empty).pair (atom .nil)) push).snd

def combine : Code ℝ (fun x : ℕ × Arc × Arcs => Pricing.combine x.1 x.2.1 x.2.2) :=
  (((arg.fst.pair arg.snd.fst).seq key).pair
    (arg.snd.fst.snd.fst.pair (arg.snd.fst.snd.snd.fst.pair
      ((arg.fst.pair (arg.snd.snd.map arg.snd.snd.snd.snd)).seq middle)))).pair arg.snd.snd.len

def item : Code ℝ (fun x : ((ℕ × Arcs) × Bags Arc) × Arc =>
    Pricing.combine x.1.1.1 x.2 (bucket (x.1.1.1+x.1.1.1) x.1.2 (Pricing.key x.1.1.1 x.2))) :=
  let n := arg.fst.fst.fst
  (n.pair (arg.snd.pair (((n.seq bits).pair (arg.fst.snd.pair
    ((n.pair arg.snd).seq key))).seq Trie.P.bucket))).seq combine

def aggregate : Code ℝ (fun x : ℕ × Arcs => Pricing.aggregate x.1 x.2) :=
  bins.extend ((arg.fst.seq reps).map item)

def small : Code ℝ (fun x : ℕ × Arcs => Pricing.small x.1 x.2) :=
  (((arg.fst.seq bits).pair aggregate).seq Circ.Program.run).snd

variable {n : ℕ} {X : Finset ℕ} {l : Arcs}

theorem key_time (n : ℕ) (e : Arc) : key.time (n,e) ≤ 26*n+45 := by
  have := Circ.Program.power_t (W := ℝ) n
  unfold key; scalar_time; omega

theorem bins_time (n : ℕ) (l : Arcs) :
    bins.time (n,l) ≤ 900*(n+1)*l.length+11 := by
  unfold bins
  apply le_trans (backward_le _ _ _ _ (900*n+875) ?_)
  · scalar_time; ring_nf; omega
  · intro e _ t
    have := Trie.P.add_time (n+n) t (Pricing.key n e) e
    have := key_time n e
    unfold bits; scalar_time; omega

theorem reps_time (n : ℕ) (l : Arcs) :
    reps.time (n,l) ≤ 900*(n+1)*l.length+13 := by
  rw [reps,snd,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (backward_le _ _ _ _ (900*n+875) ?_) _) _)
  · scalar_time; ring_nf; omega
  · intro e _ t
    have := Trie.P.get_time (W := ℝ) (n+n) (Pricing.key n e) t.1
    have := Trie.P.write_time (W := ℝ) (n+n) (Pricing.key n e) t.1 (some true)
    have := key_time n e
    unfold push; apply le_trans (branch_sum _ _ _ _); unfold bits; scalar_time; omega

theorem combine_time (e : Arc) (h : l.length ≤ 2^n) :
    combine.time (n,e,l) ≤ 700*(n+1)*(l.length+1) := by
  have := key_time n e
  have hm := middle_time (n := n) (l := l.map wt) (by rwa [List.length_map])
  rw [List.length_map] at hm
  have h1 := len_le (W := ℝ) arg.snd.snd (n,e,l)
  have h2 := map_le (W := ℝ) arg.snd.snd arg.snd.snd.snd.snd (n,e,l) 9
    (by intro a _; scalar_time; decide)
  unfold combine; scalar_time
  simp only [arg,snd,time_atom,WM.Machine.Op.steps,time_seq] at h1 h2
  simp only [show (fun a : Arc => a.2.2.2) = wt from rfl]
  ring_nf at *; omega

theorem item_time (h : Fits n X l) (e : Arc) (he : e ∈ Pricing.reps n l) :
    item.time (((n,l),Pricing.bins n l),e) ≤
      1200*(n+1) + 700*(n+1)*(block n l e).length := by
  have := key_time n e
  have := Trie.P.bucket_time (n+n) (Pricing.bins n l) (Pricing.key n e)
  have := combine_time e ((h.block_length he).trans h.length.le)
  unfold block at *
  unfold item bits; scalar_time; ring_nf at *; omega

theorem aggregate_time (h : Fits n X l) :
    aggregate.time (n,l) ≤ 4000*(n+1)*(l.length+1) := by
  have := reps_time n l
  have := bins_time n l
  have := Nat.mul_le_mul_left (43+1200*(n+1)) h.sub.length_le
  unfold aggregate Code.extend; rw [time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (map_charge _ _ _
    (block n l) (1200*(n+1)) (700*(n+1)) (item_time h)) _) _)
  scalar_time; rw [h.perm.length_eq]; ring_nf at *; omega

theorem small_time (h : Fits n X l) :
    small.time (n,l) ≤ 4000*(n+1)*(l.length+1) + 100000*(n+1)^2*(X.card^2+1)^4 := by
  have hh := (Circ.Program.run_t (n+n) (Pricing.aggregate n l)).trans (Circ.Program.polynomial _ _)
  have ht := hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h.count 1) 4))
  have := aggregate_time h
  unfold small bits; scalar_time
  ring_nf at *; omega

end
end WM.Pricing.P
