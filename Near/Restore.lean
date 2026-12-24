import Near.Leaf
import WeightedMatching.Parallel.Basic

namespace WM.Near
open Machine Machine.Code
noncomputable section

/-- The same bipartite incidence list. Weights and record numbers may change. -/
structure Sync (G H : Instance ℝ) : Prop where
  left : G.l = H.l
  right : G.r = H.r
  edges : G.edges.map ends = H.edges.map ends

variable {G H : Instance ℝ} {q : List Ends} {m : EList} {n : ℕ}

theorem Sync.symm (h : Sync G H) : Sync H G :=
  ⟨h.left.symm,h.right.symm,h.edges.symm⟩

theorem Sync.size (h : Sync G H) : G.m = H.m := by
  simpa only [List.length_map] using congrArg List.length h.edges

def offset (r : ℕ) (p : Ends) := p.1*r+p.2
theorem addr (G : Instance ℝ) :
    (G.edges.map ends).map (offset G.r) = G.edges.map (address G.r) := by
  rw [List.map_map]; rfl

theorem Sync.simple (h : Sync G H) (hs : Simple G) : Simple H := by
  unfold Simple at *
  rwa [← addr,h.edges,h.right,addr] at hs

def accept (n : ℕ) (t : Trie.T ℕ) (e : EdgeR) :=
  decide (Trie.lookup n t (src e) 0 = dst e)
def restore (n : ℕ) (q : List Ends) (l : EList) :=
  l.filter (accept n (Trie.table n q))

theorem table_correct (hp : Perfect H m) (hw : H.l ≤ 2^n)
    (hq : q.Perm (m.map ends)) {e : EdgeR} (hu : src e < H.l) :
    accept n (Trie.table n q) e ↔ ends e ∈ m.map ends := by
  have hf : ∀ p ∈ q, p.1 < 2^n := by
    intro p hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (hq.mem_iff.mp hx)
    exact (H.bounds a (hp.sub ha)).1.trans_le hw
  have hh : ∀ a ∈ m, Trie.get n (Trie.table n q) (src a) = some (dst a) := by
    intro a ha
    refine Trie.table_eq hf (hq.mem_iff.mpr (List.mem_map_of_mem ha : ends a ∈ _)) ?_
    intro b hb he
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (hq.mem_iff.mp hb)
    rw [hp.toMatching.src_unique ha hc he]
    rfl
  simp only [accept,decide_eq_true_eq,Trie.lookup]
  constructor
  · intro h
    obtain ⟨a,ha,hx⟩ := List.mem_map.mp (hp.coverL _ hu)
    rw [← hx,hh a ha] at h
    exact List.mem_map.mpr ⟨a,ha,Prod.ext hx h⟩
  · intro h
    obtain ⟨a,ha,he⟩ := List.mem_map.mp h
    rw [← (show src a = src e from congrArg (@Prod.fst ℕ ℕ) he),hh a ha]
    exact congrArg (@Prod.snd ℕ ℕ) he

theorem restore_perfect (h : Sync G H) (hs : Simple G) (hw : G.l ≤ 2^n)
    (hp : Perfect H m) (hq : q.Perm (m.map ends)) :
    Perfect G (restore n q G.edges) := by
  let l := restore n q G.edges
  have hl : l.Sublist G.edges := List.filter_sublist
  have hlookup (e : EdgeR) (he : e ∈ G.edges) :
      accept n (Trie.table n q) e ↔ ends e ∈ m.map ends :=
    table_correct hp (h.left ▸ hw) hq (h.left ▸ (G.bounds e he).1)
  have h₁ : l.map ends ⊆ m.map ends := by
    intro p h'
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h'
    obtain ⟨he,hv⟩ := List.mem_filter.mp he
    exact (hlookup e he).mp hv
  have h₂ : m.map ends ⊆ l.map ends := by
    intro p h'
    have ha : p ∈ G.edges.map ends := h.edges.symm ▸ (List.map_subset ends hp.sub h')
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,(hlookup _ he).mpr h'⟩,rfl⟩
  have hd : (G.edges.map ends).Nodup :=
    List.Nodup.of_map (offset G.r) (by rw [addr]; exact hs)
  have hm : (m.map ends).Nodup :=
    List.Nodup.of_map Prod.fst (by rw [List.map_map]; exact hp.left)
  have he : (l.map ends).Perm (m.map ends) :=
    ((hd.sublist (hl.map _)).subperm h₁).perm_of_length_le (hm.subperm h₂).length_le
  have hu : (l.map src).Perm (m.map src) := by
    have hh := he.map Prod.fst
    rw [List.map_map,List.map_map] at hh; exact hh
  have hv : (l.map dst).Perm (m.map dst) := by
    have hh := he.map Prod.snd
    rw [List.map_map,List.map_map] at hh; exact hh
  exact ⟨⟨hl.subset,hu.nodup_iff.mpr hp.left,hv.nodup_iff.mpr hp.right⟩,
    fun u hx => hu.mem_iff.mpr (hp.coverL u (h.left ▸ hx)),
    fun v hx => hv.mem_iff.mpr (hp.coverR v (h.right ▸ hx))⟩

theorem Sync.feasible (h : Sync G H) (hs : Simple G) (hw : G.l ≤ 2^n)
    (hp : ∃ m, Perfect G m) : ∃ r, Perfect H r := by
  obtain ⟨m,hm⟩ := hp
  exact ⟨_,restore_perfect h.symm (h.simple hs) (h.left ▸ hw) hm (List.Perm.refl _)⟩

def restoreFee (n a b : ℕ) := 500*(n+1)*(a+b+1)

namespace P
def accept : Code ℝ (fun x : (ℕ × Trie.T ℕ) × EdgeR =>
    Near.accept x.1.1 x.1.2 x.2) :=
  (((arg.fst.fst.pair (arg.fst.snd.pair arg.snd.snd.fst)).seq Trie.P.get).binary
    (atom .zeroI) .getD).binary arg.snd.snd.snd.fst .eqI
def select : Code ℝ (fun x : (ℕ × Trie.T ℕ) × EList =>
    x.2.filter (Near.accept x.1.1 x.1.2)) :=
  arg.snd.filter ((arg.fst.fst.pair arg.snd).seq accept)
def restore : Code ℝ (fun x : ℕ × List Ends × EList =>
    Near.restore x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair ((arg.fst.pair arg.snd.fst).seq Trie.P.table)).pair arg.snd.snd).seq select

theorem accept_time (n : ℕ) (t : Trie.T ℕ) (e : EdgeR) :
    accept.time ((n,t),e) ≤ 151*n+93 := by
  have := Trie.P.get_time (W:=ℝ) n (src e) t
  unfold accept; scalar_time; unfold src at *; omega

theorem select_time (n : ℕ) (t : Trie.T ℕ) (l : EList) :
    select.time ((n,t),l) ≤ (151*n+180)*l.length+9 := by
  unfold select
  apply le_trans (filter_le _ _ _ (151*n+120) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro e _
    have := accept_time n t e; scalar_time; omega

theorem restore_time (n : ℕ) (q : List Ends) (l : EList) :
    restore.time (n,q,l) ≤ restoreFee n q.length l.length := by
  have := select_time n (Trie.table n q) l
  have := Trie.P.table_time (W:=ℝ) n q
  unfold restore restoreFee; scalar_time
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at *; omega
end P
end
end WM.Near
