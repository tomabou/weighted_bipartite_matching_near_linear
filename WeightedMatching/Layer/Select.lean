import WeightedMatching.Layer.Index

namespace WM.Layer.P
open Machine Machine.Code Trie
noncomputable section
def idOf : Code ℝ key := arg.fst.fst
def lhs : Code ℝ L := arg.fst.snd.fst
def rhs : Code ℝ R := arg.fst.snd.snd.fst
def build : Code ℝ (fun x : ℕ × List Arc => Layer.build x.1 x.2) :=
  ((Trie.P.group lhs).pair (Trie.P.group rhs)).pair (atom .empty)
def hide : Code ℝ (fun x : ℕ × Index × Arc => Layer.hide x.1 x.2.1 x.2.2) :=
  arg.snd.fst.fst.pair ((arg.fst.pair (arg.snd.fst.snd.pair
    ((arg.snd.snd.seq idOf).pair (atom (.flag true))))).seq Trie.P.store)
def live : Code ℝ (fun x : ℕ × Index × Arc => Layer.live x.1 x.2.1 x.2.2) :=
  (((arg.fst.pair (arg.snd.fst.snd.pair (arg.snd.snd.seq idOf))).seq Trie.P.get).unary .present).unary .negB
def adj : Code ℝ (fun x : ℕ × Index × ℕ => Layer.adj x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair (arg.snd.fst.fst.fst.pair arg.snd.snd)).seq Trie.P.bucket).append
    ((arg.fst.pair (arg.snd.fst.fst.snd.pair arg.snd.snd)).seq Trie.P.bucket)
def raw : Code ℝ (fun x : ℕ × Index × List ℕ => Layer.raw x.1 x.2.1 x.2.2) :=
  arg.snd.snd.flatMap ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq adj)
def entries : Code ℝ (fun x : ℕ × Index × List Arc => Layer.entries x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair arg.snd.snd).seq (Trie.P.unique idOf)).filter
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq live)
def select : Code ℝ (fun x : ℕ × Index × List ℕ => Layer.select x.1 x.2.1 x.2.2) :=
  raw.extend ((arg.fst.snd.snd.len.binary arg.snd.len .plusI).pair
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq entries))

theorem build_time (n : ℕ) (l : List Arc) : build.time (n,l) ≤ 800*(n+1)*l.length+25 := by
  have := Trie.P.group_time lhs (c:=10) (by intro; unfold lhs; scalar_time; omega) n l
  have := Trie.P.group_time rhs (c:=10) (by intro; unfold rhs; scalar_time; omega) n l
  unfold build; scalar_time; ring_nf at *; omega
theorem hide_time (n : ℕ) (t : Index) (e : Arc) : hide.time (n,t,e) ≤ 231*n+150 := by
  have := Trie.P.store_time n t.2 (key e) true
  unfold hide idOf key number at *; scalar_time; omega
theorem live_time (n : ℕ) (t : Index) (e : Arc) : live.time (n,t,e) ≤ 151*n+80 := by
  have := Trie.P.get_time (W:=ℝ) n (key e) t.2
  unfold live idOf key number at *; scalar_time; omega
theorem adj_time (n : ℕ) (t : Index) (v : ℕ) :
    adj.time (n,t,v) ≤ 302*n+180+38*(Layer.adj n t v).length := by
  have := Trie.P.bucket_time n t.1.1 v
  have := Trie.P.bucket_time n t.1.2 v
  apply le_trans (append_le _ _ _)
  unfold Layer.adj; rw [List.length_append]; scalar_time; omega
theorem raw_time (n : ℕ) (t : Index) (w : List ℕ) :
    raw.time (n,t,w) ≤ 330*(n+1)*w.length+76*(Layer.raw n t w).length+12 := by
  apply le_trans (flatMap_pay _ _ _ (302*n+200) 38 ?_)
  · unfold Layer.raw; scalar_time; ring_nf; omega
  · intro i _; have := adj_time n t i; scalar_time; omega

theorem entries_time (n : ℕ) (t : Index) (l : List Arc) (hb : Bounded n key l) :
    entries.time (n,t,l) ≤ 600*(n+1)*l.length+40 := by
  have := Trie.P.unique_time idOf (c:=5) (by intro; exact le_rfl) n l
  have hh := Nat.mul_le_mul_left (49+(151*n+100)) (unique_sub hb).length_le
  apply le_trans (filter_le _ _ _ (151*n+100) ?_)
  · scalar_time; ring_nf at *; omega
  · intro e _; have := live_time n t e; scalar_time; omega
theorem select_time {n : ℕ} {B : Base} {H : SetE} {t : Index} (h : Current B n H t)
    {w : List ℕ} (hw : w.toFinset ⊆ B.X) :
    select.time (n,t,w) ≤ 800*(n+1)*((Layer.select n t w).1+1) := by
  have hb : Bounded n key (Layer.raw n t w) :=
    fun e he => h.edges e (mem_touch.mp ((h.mem_raw hw e).mp he)).1
  have := entries_time _ t _ hb
  have := raw_time n t w
  have := len_le (W := ℝ) (l := fun u : (ℕ × Index × List ℕ) × List Arc => u.1.2.2)
    arg.fst.snd.snd ((n,t,w),Layer.raw n t w)
  have := len_le (W := ℝ) (l := fun u : (ℕ × Index × List ℕ) × List Arc => u.2)
    arg.snd ((n,t,w),Layer.raw n t w)
  unfold select Layer.select
  scalar_time; simp only [arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps] at *; ring_nf at *; omega

end
end WM.Layer.P
