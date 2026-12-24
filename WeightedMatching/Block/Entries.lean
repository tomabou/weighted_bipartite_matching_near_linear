import WeightedMatching.Block.Branch
namespace WM.Route.Block
open Cut Refine Finset Trie Machine Machine.Code
open Repair (bitsOf)
noncomputable section
def get (d : ℕ) (p : Repair.Rule) (t : Board) (i : ℕ) :=
  lookup (bitsOf p) t.2.2 i (Panel.init d p,Tally.zero)
def replace (n : ℕ) (t : Board) (i : ℕ) (x : Packet) : Board :=
  (t.1,t.2.1,put n t.2.2 (i,x))
def fork (n : ℕ) (t : Board) (i : ℕ) (u : Split) : Board :=
  (t.1+1,assign n t.2.1 t.1 u.2.1,put n (put n t.2.2 (i,u.1.1)) (t.1,u.1.2))
def note (t : Board) (i : ℕ) (u : Split) : Notice := (i,t.1,u.2.2)
def next (s : Owners) (t : Board) (u : Split) := redirect s t.1 u.2.1.toFinset

namespace P
def get (d : ℕ) : Code ℝ (fun x : Repair.Rule × Board × ℕ => Block.get d x.1 x.2.1 x.2.2) :=
  (((arg.fst.seq Repair.P.bitsOf).pair (arg.snd.fst.snd.snd.pair arg.snd.snd)).seq
    Trie.P.get).binary ((arg.fst.seq (Panel.P.init d)).pair Tally.P.zero) .getD
def replace : Code ℝ (fun x : ℕ × Board × ℕ × Packet => Block.replace x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  arg.snd.fst.fst.pair (arg.snd.fst.snd.fst.pair
    ((arg.fst.pair (arg.snd.fst.snd.snd.pair arg.snd.snd)).seq Trie.P.store))
def fork : Code ℝ (fun x : ℕ × Board × ℕ × Split => Block.fork x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let j := arg.snd.fst.fst
  let rest := arg.snd.snd.snd
  let a := (arg.fst.pair (arg.snd.fst.snd.snd.pair (arg.snd.snd.fst.pair rest.fst.fst))).seq Trie.P.store
  (j.binary (atom .oneI) .plusI).pair (((arg.fst.pair (arg.snd.fst.snd.fst.pair
    (j.pair rest.snd.fst))).seq Refine.P.assign).pair
    ((arg.fst.pair (a.pair (j.pair rest.fst.snd))).seq Trie.P.store))
theorem get_time (d : ℕ) (p : Repair.Rule) (t : Board) (i : ℕ) :
    (get d).time (p,t,i) ≤ 151*bitsOf p+22*d+320 := by
  have := Trie.P.get_time (W := ℝ) (bitsOf p) i t.2.2
  have := Panel.P.init_time p d
  unfold get Repair.P.bitsOf Tally.P.zero; scalar_time; omega
theorem replace_time (n : ℕ) (t : Board) (i : ℕ) (x : Packet) :
    replace.time (n,t,i,x) ≤ 231*n+150 := by
  have := Trie.P.store_time n t.2.2 i x
  unfold replace; scalar_time; omega
theorem fork_time (n : ℕ) (t : Board) (i : ℕ) (u : Split) :
    fork.time (n,t,i,u) ≤ 462*n+360+250*(n+1)*u.2.1.length := by
  have := Trie.P.store_time n t.2.2 i u.1.1
  have := Trie.P.store_time n (put n t.2.2 (i,u.1.1)) t.1 u.1.2
  have := Refine.P.assign_time n t.2.1 t.1 u.2.1
  unfold fork; scalar_time; omega
end P
variable {a : Setup} {z : World} {s : Owners} {t : Board} {l : List ℕ} {i j : ℕ}
  {u : Split} {c k : ℕ}

theorem get_replace (hf : t.1 < 2^a.n) (hi : i < t.1) (hj : j < t.1) (x : Packet) :
    a.get (replace a.n t i x) j = if j=i then x else a.get t j :=
  Panel.lookup_put _ _ _ (hi.trans hf) (hj.trans hf)
theorem get_fork (hf : t.1 < 2^a.n) (hi : i < t.1) (hj : j < t.1+1) (u : Split) :
    a.get (fork a.n t i u) j = if j=t.1 then u.1.2 else if j=i then u.1.1 else a.get t j := by
  have h' : j < 2^a.n := by omega
  simp only [Setup.get,fork,Panel.lookup_put _ _ _ hf h',Panel.lookup_put _ _ _ (hi.trans hf) h']
theorem replace_total (hf : t.1 < 2^a.n) (hi : i < t.1) (x : Packet) (f : Packet → ℕ) :
    a.total (replace a.n t i x) f + f (a.get t i) = a.total t f + f x := by
  let q := replace a.n t i x
  have hh : ∑ j ∈ (range t.1).erase i, f (a.get q j) = ∑ j ∈ (range t.1).erase i, f (a.get t j) := by
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    rw [show q = replace a.n t i x from rfl,get_replace hf hi (mem_range.mp hj),if_neg hne]
  unfold Setup.total
  change (∑ j ∈ range t.1, f (a.get q j)) + _ = _ + _
  rw [← sum_erase_add _ _ (mem_range.mpr hi),hh,← sum_erase_add (range t.1) (fun j => f (a.get t j)) (mem_range.mpr hi)]
  rw [show q = replace a.n t i x from rfl,get_replace hf hi hi,if_pos rfl]; omega

theorem fork_total (hf : t.1 < 2^a.n) (hi : i < t.1) (u : Split) (f : Packet → ℕ) :
    a.total (fork a.n t i u) f + f (a.get t i) = a.total t f + f u.1.1 + f u.1.2 := by
  have he : ∑ j ∈ range t.1, f (a.get (fork a.n t i u) j) = a.total (replace a.n t i u.1.1) f := by
    refine sum_congr rfl fun j hj => ?_
    have : j < t.1 := mem_range.mp hj
    rw [get_fork hf hi (by omega),if_neg (by omega),get_replace hf hi this]
  have hh := replace_total hf hi u.1.1 f
  change (∑ j ∈ range (t.1+1), _) + _ = _
  rw [sum_range_succ,he,get_fork hf hi (Nat.lt_succ_self _),if_pos rfl]; omega

end
end WM.Route.Block
