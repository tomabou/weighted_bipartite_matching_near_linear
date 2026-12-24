import WeightedMatching.Pricing.Reduce
namespace WM.Pricing.P
open Machine Machine.Code Trie
open Route (Token)
open Route.Transfer (Roll sheet)
noncomputable section

abbrev Heap := (ℕ × T ℝ) × Bags Token
abbrev Compress := (ℕ × T ℝ) × Roll × List ℕ
def heap : Code ℝ (fun x : Compress =>
    (x.1,group x.1.1 Prod.fst (sheet x.2.1))) :=
  arg.fst.pair ((arg.fst.fst.pair (arg.snd.fst.seq Route.Transfer.P.assign)).seq (Trie.P.group arg.fst))
def prices : Code ℝ (fun x : (ℕ × T ℝ) × List Token =>
    Pricing.middle x.1.1 (x.2.map fun e => price x.1.1 x.1.2 e.2)) :=
  (arg.fst.fst.pair
    (arg.snd.map ((arg.fst.fst.fst.pair (arg.fst.fst.snd.pair arg.snd.snd)).seq Trie.P.price))).seq middle
def result : Code ℝ (fun x : (Heap × List ℕ) × ℕ => (x.2,Pricing.middle x.1.1.1.1
    ((bucket x.1.1.1.1 x.1.1.2 x.2).map fun e => price x.1.1.1.1 x.1.1.1.2 e.2))) :=
  arg.snd.pair ((arg.fst.fst.fst.pair
    ((arg.fst.fst.fst.fst.pair (arg.fst.fst.snd.pair arg.snd)).seq Trie.P.bucket)).seq prices)
def summarize : Code ℝ (fun x : Heap × List ℕ =>
    tabulate x.1.1.1 x.2 (fun v => Pricing.middle x.1.1.1
      ((bucket x.1.1.1 x.1.2 v).map fun e => price x.1.1.1 x.1.1.2 e.2))) :=
  (arg.fst.fst.fst.pair (arg.snd.map result)).seq Trie.P.table
def reduce : Code ℝ (fun x : Compress => Pricing.reduce x.1.1 x.2.1 x.1.2 x.2.2) :=
  (heap.pair arg.snd.snd).seq summarize

variable {n k : ℕ} {r : Roll} {m : Route.Cut.Mass} {w : List ℕ} {v : ℕ} {l : List Token}

theorem heap_time (h : CopyData n k r m w) (p : T ℝ) :
    heap.time ((n,p),r,w) ≤ 600*(n+1)*r.2.length+60 := by
  have ha := Route.Transfer.P.assign_time r.1 r.2
  rw [h.roster.book,Prod.mk.eta] at ha
  have hg := Trie.P.group_time (key := @Prod.fst ℕ ℕ) arg.fst (c := 3)
    (by intro; scalar_time; decide) n (sheet r)
  rw [sheet,Route.Transfer.assign,List.length_map] at hg
  rw [heap,time_pair,time_seq _ (Trie.P.group _)]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_left hg _) _) _) _)
  scalar_time; ring_nf at *; omega

theorem prices_time (h : l.length ≤ 2^n) (p : T ℝ) :
    prices.time ((n,p),l) ≤ 750*(n+1)*(l.length+1) := by
  have hm := middle_time (n := n) (l := l.map fun e => price n p e.2)
    (by rwa [List.length_map])
  rw [List.length_map] at hm
  rw [prices,time_seq,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add_left (map_le _ _ _ (151*n+80) ?_) _) _) hm) _)
  · scalar_time; ring_nf; omega
  · intro a _; have := Trie.P.price_time n p a.2; scalar_time; omega

theorem result_time (h : CopyData n k r m w) (p : T ℝ) (v : ℕ) (hv : v ∈ w) :
    result.time ((((n,p),group n Prod.fst (sheet r)),w),v) ≤
      1000*(n+1)+750*(n+1)*(row n r v).length := by
  have := Trie.P.bucket_time n (group n Prod.fst (sheet r)) v
  rw [result,time_pair,time_seq _ prices]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_left (prices_time (h.le hv) p) _) _) _) _)
  scalar_time; ring_nf at *; omega

theorem summarize_time (h : CopyData n k r m w) (p : T ℝ) :
    summarize.time (((n,p),group n Prod.fst (sheet r)),w) ≤
      1400*(n+1)*(w.length+r.2.length+1) := by
  rw [summarize,time_seq,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add_left (map_charge _ _ _ (row n r) _ _ (result_time h p)) _) _) (Trie.P.table_time _ _)) _)
  rw [List.length_map]; scalar_time; rw [h.size]; ring_nf; omega

theorem reduce_time (h : CopyData n k r m w) (p : T ℝ) :
    reduce.time ((n,p),r,w) ≤ 2100*(n+1)*(w.length+r.2.length+1) := by
  rw [reduce,time_seq,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_right (heap_time h p) _) _) (summarize_time h p)) _)
  scalar_time; ring_nf; omega
end
end WM.Pricing.P
