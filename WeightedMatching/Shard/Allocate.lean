import WeightedMatching.Shard.Loads
namespace WM.Route.Shard
open Cut Repair Panel Finset Trie Machine Machine.Code
noncomputable section
abbrev Both := Panel.Part × Panel.Part
def side (n : ℕ) (t : Mask) (e : Edge) :=
  if member n t e.2.1 then (e.2.2,e.2.1) else (e.2.1,e.2.2)
def ends (n : ℕ) (t : Mask) (l : List Edge) := l.map (side n t)
def sides (s : Scene) (w : List ℕ) :=
  ends (width s) (mask (width s) w) (Panel.boundary s w)
def allocate (x : Panel.Part) (θ : ℕ) (l : List ℕ) := l.foldl (fun a v => Panel.grow a v θ) x
def adjust (θ : ℕ) (q : Both) (l : List (ℕ × ℕ)) : Both :=
  (allocate q.1 θ (l.map Prod.fst),allocate q.2 θ (l.map Prod.snd))
def infl (m : Mass) (θ : ℕ) (l : List ℕ) : Mass := fun v => m v+θ*l.count v

variable {p : Rule} {V S U : Verts} {E J : Edges} {m : Mass} {g d θ v n : ℕ} {e : Edge}
  {x : Panel.Part} {s : Scene} {w : List ℕ} {l : List Edge} {t : Mask}

theorem side_ends (he : e ∈ border E w.toFinset) (hc : Closed V E) (hf : Tally.Fit n V)
    (hs : w.toFinset ⊆ V) :
    (side n (mask n w) e).1 ∈ V \ w.toFinset ∧ (side n (mask n w) e).2 ∈ w.toFinset := by
  obtain ⟨he,ht⟩ := mem_filter.mp he
  obtain ⟨ha,hb⟩ := hc _ he
  have hi : Fits n w := fun _ hv => hf _ (hs (List.mem_toFinset.mpr hv))
  have hx : member n (mask n w) e.2.1 = decide (e.2.1 ∈ w.toFinset) :=
    Bool.eq_iff_iff.mpr (by rw [member_mask hi (hf _ ha),decide_eq_true_eq,List.mem_toFinset])
  rw [side,hx]
  by_cases h1 : e.2.1 ∈ w.toFinset <;> by_cases h2 : e.2.2 ∈ w.toFinset <;>
    simp [across,h1,h2,ha,hb] at ht ⊢

theorem count_ends (n : ℕ) (t : Mask) (hn : l.Nodup) (v : ℕ) :
    ((ends n t l).map Prod.fst).count v + ((ends n t l).map Prod.snd).count v =
    degree l.toFinset v := by
  have he : ∀ r : List ℕ, r.count v = (r.map (fun a => if a=v then 1 else 0)).sum := by
    intro r; induction r with
    | nil => simp
    | cons a r ih => by_cases h : a=v <;> simp [h,ih,add_comm]
  rw [he,he,degree_eq,ends,List.map_map,List.map_map,List.map_map,List.map_map,
    ← List.sum_toFinset _ hn,← List.sum_toFinset _ hn,← sum_add_distrib]
  exact sum_congr rfl (fun e _ => by simp only [Function.comp_apply,side]; split <;> simp [add_comm])

structure Pairing (V S : Verts) (B : Edges) (l : List (ℕ × ℕ)) : Prop where
  left : ∀ v ∈ l.map Prod.fst, v ∈ V \ S
  right : ∀ v ∈ l.map Prod.snd, v ∈ S
  size : l.length = B.card
  counts : ∀ v, (l.map Prod.fst).count v + (l.map Prod.snd).count v = degree B v

theorem pairing (h : Core p V E m s) (hs : w.toFinset ⊆ V) :
    Pairing V w.toFinset (border E w.toFinset) (sides s w) := by
  obtain ⟨hn,he⟩ := h.boundary hs
  have hf : Tally.Fit (width s) V := by rw [h.width]; exact h.table.fit
  have hu : ∀ a ∈ sides s w, a.1 ∈ V \ w.toFinset ∧ a.2 ∈ w.toFinset := by
    intro a ha
    obtain ⟨e,hl,rfl⟩ := List.mem_map.mp ha
    exact side_ends (by rw [← he]; exact List.mem_toFinset.mpr hl) h.graph.ends hf hs
  constructor
  · intro v hv; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv; exact (hu _ ha).1
  · intro v hv; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv; exact (hu _ ha).2
  · rw [sides,ends,List.length_map,← he,List.toFinset_card_of_nodup hn]
  · intro v; rw [← he]; exact count_ends _ _ hn _

theorem adjusted (θ : ℕ) (m : Mass) {r : List (ℕ × ℕ)} (h : Pairing V S E r) :
    (∀ v ∈ V \ S, charged m θ E v = infl m θ (r.map Prod.fst) v) ∧
    (∀ v ∈ S, charged m θ E v = infl m θ (r.map Prod.snd) v) := by
  constructor
  · intro v hv
    have he : v ∉ r.map Prod.snd := fun he => (mem_sdiff.mp hv).2 (h.right v he)
    rw [charged,← h.counts,List.count_eq_zero_of_not_mem he,add_zero]; rfl
  · intro v hv
    have he : v ∉ r.map Prod.fst := fun he => (mem_sdiff.mp (h.left v he)).2 hv
    rw [charged,← h.counts,List.count_eq_zero_of_not_mem he,zero_add]; rfl

namespace P
def side : Code ℝ (fun a : ℕ × Mask × Edge => Shard.side a.1 a.2.1 a.2.2) :=
  branch ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd.fst)).seq Trie.P.member)
    (arg.snd.snd.snd.snd.pair arg.snd.snd.snd.fst) arg.snd.snd.snd
def ends : Code ℝ (fun a : ℕ × Mask × List Edge => Shard.ends a.1 a.2.1 a.2.2) :=
  arg.snd.snd.map ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq side)
def sides : Code ℝ (fun a : Scene × List ℕ => Shard.sides a.1 a.2) :=
  let n := arg.fst.seq Repair.P.width
  (n.pair (((n.pair arg.snd).seq Trie.P.mask).pair Panel.P.boundary)).seq ends
def allocate : Code ℝ (fun a : Panel.Part × ℕ × List ℕ => Shard.allocate a.1 a.2.1 a.2.2) :=
  scan arg.snd.snd arg.fst
    ((arg.snd.fst.pair (arg.snd.snd.pair arg.fst.snd.fst)).seq Panel.P.grow)
def adjust : Code ℝ (fun a : ℕ × Both × List (ℕ × ℕ) => Shard.adjust a.1 a.2.1 a.2.2) :=
  ((arg.snd.fst.fst.pair (arg.fst.pair (arg.snd.snd.map arg.snd.fst))).seq allocate).pair
    ((arg.snd.fst.snd.pair (arg.fst.pair (arg.snd.snd.map arg.snd.snd))).seq allocate)
theorem side_time (n : ℕ) (t : Mask) (e : Edge) :
    side.time (n,t,e) ≤ 151*n+100 := by
  have := Trie.P.member_time n t e.2.1
  unfold side; scalar_time; split <;> omega
theorem ends_time (n : ℕ) (t : Mask) (l : List Edge) :
    ends.time (n,t,l) ≤ (151*n+165)*l.length+11 := by
  apply le_trans (map_le _ _ _ (151*n+122) ?_)
  · scalar_time; ring_nf; omega
  · intro e _; have := side_time n t e; scalar_time; omega
theorem sides_time (h : Core p V E m s) (hn : w.Nodup) (hs : w.toFinset ⊆ V) :
    sides.time (s,w) ≤ 3000*(bitsOf p+1)*(volume m w.toFinset+1) := by
  have hb := Panel.P.boundary_time h hn hs
  have hm := Trie.P.mask_time (width s) w
  have ht := ends_time (width s) (mask (width s) w) (Panel.boundary s w)
  obtain ⟨hu,_,hv⟩ := h.local_size hn hs
  have := Nat.mul_le_mul_left (151*bitsOf p+165)
    ((show (Panel.boundary s w).length ≤ _ from List.length_filter_le _ _).trans hv)
  have := Nat.mul_le_mul_left (382*bitsOf p+211) hu
  have hw : Repair.P.width.time s ≤ 20 := by
    unfold Repair.P.width Repair.P.bitsOf Repair.P.law; scalar_time; omega
  unfold sides; scalar_time; rw [h.width] at hm ht ⊢; ring_nf at *; omega
end P
end
end WM.Route.Shard
