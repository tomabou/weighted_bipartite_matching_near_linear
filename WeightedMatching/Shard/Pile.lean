import WeightedMatching.Shard.Step

namespace WM.Route.Shard
open Cut Repair Panel Finset
abbrev Piece := Panel.Part
abbrev Pile := List Piece
abbrev State := Pile × Pile
def points (x : Piece) := nodes x.1
def verts (x : Piece) := (points x).toFinset
def active (x : Piece) := size x.1
def listed (l : Pile) := l.flatMap points
def total (f : Piece → ℕ) (l : Pile) := (l.map f).sum
def kept (J : Edges) (x : Piece) := (induced J (verts x)).card
def rank (x : Piece) := 2*(points x).length-1

def Pending (p : Rule) (d θ : ℕ) (J : Edges) (x : Piece) :=
  ∃ V m, Ready p d θ J V m x
def Stable (p : Rule) (d θ : ℕ) (J : Edges) (x : Piece) :=
  ∃ V m, Ready p d θ J V m x ∧ Expands V (induced J V) m (quality p d)

structure Partition (p : Rule) (d θ : ℕ) (J : Edges) (x : Piece) (l : Pile) : Prop where
  blocks : ∀ a ∈ l, Stable p d θ J a
  perm : (listed l).Perm (points x)
  supply : ∃ k, total (kept J) l + k = kept J x ∧
    ratio p*k ≤ 2*integral x ∧ total active l = active x + 2*θ*k

structure Correct (p : Rule) (d θ : ℕ) (J : Edges) (x : Piece) (s : State) : Prop where
  todo : ∀ a ∈ s.1, Pending p d θ J a
  done : ∀ a ∈ s.2, Stable p d θ J a
  perm : (listed s.1 ++ listed s.2).Perm (points x)
  supply : ∃ k, total (kept J) s.1 + total (kept J) s.2 + k = kept J x ∧
    ratio p*k+2*total integral s.1 ≤ 2*integral x ∧
    total active s.1 + total active s.2 = active x + 2*θ*k

variable {p : Rule} {V S : Verts} {J : Edges} {m : Mass} {d θ : ℕ}
  {x a b y : Piece} {l q : Pile}

@[simp] theorem total_nil (f : Piece → ℕ) : total f [] = 0 := rfl
@[simp] theorem total_cons (f : Piece → ℕ) (x : Piece) (l : Pile) :
    total f (x::l) = f x+total f l := List.sum_cons
@[simp] theorem listed_cons (x : Piece) (l : Pile) :
    listed (x::l) = points x ++ listed l := rfl

theorem Ready.points (h : Ready p d θ J V m x) :
    (Shard.points x).Nodup ∧ verts x = V := by
  unfold verts Shard.points nodes
  rw [h.ok.1.width]; exact h.ok.1.table.keys h.ok.1.positive

theorem Ready.length (h : Ready p d θ J V m x) :
    (Shard.points x).length = V.card := by
  rw [← List.toFinset_card_of_nodup h.points.1,← verts,h.points.2]

theorem Ready.rank (h : Ready p d θ J V m x) :
    Shard.rank x + 1 = 2*V.card := by
  have := card_pos.mpr h.ne; rw [Shard.rank,h.length]; omega
theorem Ready.rank_pos (h : Ready p d θ J V m x) : 0 < Shard.rank x := by
  have := card_pos.mpr h.ne; have := h.rank; omega
theorem Ready.limit (h : Ready p d θ J V m x) : Shard.rank x ≤ 2*active x := by
  have hc : V.card ≤ volume m V := by
    rw [← volume_unit]; exact sum_le_sum h.ok.1.positive
  have := h.rank; rw [active,h.ok.size]; omega

theorem initial (h : Ready p d θ J V m x) : Correct p d θ J x ([x],[]) := by
  refine ⟨?_,by simp,?_,⟨0,?_⟩⟩
  · intro a ha; change a ∈ [x] at ha
    rw [List.mem_singleton.mp ha]; exact ⟨V,m,h⟩
  · simp [listed]
  · simp

theorem Correct.finish (h : Correct p d θ J x ([],q)) : Partition p d θ J x q := by
  obtain ⟨k,he,hb,hv⟩ := h.supply
  exact ⟨h.done,by simpa [listed] using h.perm,k,by simpa using he,by simpa using hb,
    by simpa using hv⟩

theorem Correct.steady (h : Correct p d θ J x (y::l,q)) (hy : Ready p d θ J V m y)
    (ha : Ready p d θ J V m a) (he : Expands V (induced J V) m (quality p d)) :
    Correct p d θ J x (l,a::q) := by
  have hp : (points a).Perm (points y) :=
    List.perm_of_nodup_nodup_toFinset_eq ha.points.1 hy.points.1 (ha.points.2.trans hy.points.2.symm)
  refine ⟨fun _ hu => h.todo _ (List.mem_cons_of_mem _ hu),?_,?_,?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨V,m,ha,he⟩
    · exact h.done _ hb
  · simp only [listed_cons,← List.append_assoc]
    apply List.Perm.trans (List.perm_append_comm.append_right _)
    exact ((hp.append_right _).append_right _).trans h.perm
  · obtain ⟨k,hk,hs,hv⟩ := h.supply
    refine ⟨k,?_⟩
    have hu : kept J a = kept J y := by rw [kept,kept,ha.points.2,hy.points.2]
    have ht : active a = active y := ha.ok.size.trans hy.ok.size.symm
    simp only [total_cons,hu,ht] at hk hs hv ⊢
    omega

end WM.Route.Shard
