import WeightedMatching.Refine.Directory
namespace WM.Route.Refine.P
open Cut Finset Trie Machine Machine.Code
noncomputable section
abbrev Input := ℕ × Directory × Notice
def row : Code ℝ (fun a : ℕ × Directory × ℕ => Refine.row a.1 a.2.1 a.2.2) :=
  Trie.P.get.binary Tally.P.zero .getD
def insertRows : Code ℝ (fun a : Input × Tally.Bag × Tally.Bag =>
    Refine.insertRows a.1.1 a.1.2.1 a.1.2.2 a.2) :=
  let n := arg.fst.fst
  let t := (n.pair (arg.fst.snd.fst.pair (arg.fst.snd.snd.fst.pair arg.snd.fst))).seq Trie.P.store
  (n.pair (t.pair (arg.fst.snd.snd.snd.fst.pair arg.snd.snd))).seq Trie.P.store
def revise : Code ℝ (fun a : Input => Refine.revise a.1 a.2.1 a.2.2) :=
  ((arg.fst.pair (((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq row).pair
    arg.snd.snd.snd.snd)).seq Tally.P.partition).extend insertRows
def members : Code ℝ (fun a : ℕ × Directory × ℕ => Refine.members a.1 a.2.1 a.2.2) :=
  (arg.fst.pair row).seq Tally.P.keys
def collect : Code ℝ (fun a : ℕ × Directory × List ℕ => Refine.collect a.1 a.2.1 a.2.2) :=
  arg.snd.snd.flatMap ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq members)
def single : Code ℝ (fun a : ℕ × ℕ × List ℕ => Refine.single a.1 a.2.1 a.2.2) :=
  (arg.fst.pair ((atom .empty).pair (arg.snd.fst.pair ((arg.fst.pair arg.snd.snd).seq ones)))).seq Trie.P.store

variable {X : Verts} {n i : ℕ} {r : Owners} {l : List ℕ} {d : Directory}

theorem row_time (n : ℕ) (d : Directory) (i : ℕ) : row.time (n,d,i) ≤ 151*n+50 := by
  have := Trie.P.get_time (W := ℝ) n i d; unfold row Tally.P.zero; scalar_time; omega
theorem insertRows_time (n : ℕ) (d : Directory) (e : Notice) (b : Tally.Bag × Tally.Bag) :
    insertRows.time ((n,d,e),b) ≤ 462*n+300 := by
  have := Trie.P.store_time n d e.1 b.1
  have := Trie.P.store_time n (put n d (e.1,b.1)) e.2.1 b.2
  unfold insertRows; scalar_time; omega
theorem revise_time (n : ℕ) (d : Directory) (e : Notice) :
    revise.time (n,d,e) ≤ 920*(n+1)*(e.2.2.length+1) := by
  have := row_time n d e.1
  have := Tally.P.partition_time n (Refine.row n d e.1) e.2.2
  have := insertRows_time n d e (Tally.partition n (Refine.row n d e.1) e.2.2)
  unfold revise; scalar_time; rw [mul_add,mul_one]; omega
theorem members_time (h : Index n X r d) (hi : i ∈ names X r) :
    members.time (n,d,i) ≤ 200*(n+1)+920*(n+1)*(Refine.members n d i).length := by
  have := row_time n d i
  have := Tally.P.keys_time (h i hi).toValid
  unfold members; scalar_time; rw [h.size hi]; omega
theorem collect_time (h : Index n X r d) (hl : l.toFinset ⊆ names X r) :
    collect.time (n,d,l) ≤ 1000*(n+1)*(l.length+(Refine.collect n d l).length+1) := by
  apply le_trans (flatMap_pay _ _ _ (250*(n+1)) (920*(n+1)) ?_)
  · unfold Refine.collect; scalar_time; ring_nf; omega
  · intro i hi; have := members_time h (hl (List.mem_toFinset.mpr hi))
    scalar_time; omega
theorem single_time (n i : ℕ) (l : List ℕ) :
    single.time (n,i,l) ≤ 400*(n+1)*(l.length+1) := by
  have := ones_time n l
  have := Trie.P.store_time n .empty i (Refine.ones n l)
  unfold single; scalar_time; rw [mul_add,mul_one]; omega
end
end WM.Route.Refine.P
