import WeightedMatching.Route.Model

namespace WM.Route
open Machine Trie
variable {x : Settings} {V : Verts} {E : Edges} {r : Rows} {f : Flow}
  {i v : ℕ} {a d : Dart} {e : Edge} {p : Path}

def Descent (x : Settings) (r : Rows) (d : Dart) :=
  ht x r (tail d) = ht x r (head d) + 1

structure Valid (x : Settings) (V : Verts) (E : Edges) (r : Rows) (f : Flow) : Prop where
  bound : ∀ i ∈ V, ht x r i ≤ height x+1
  rowOK : ∀ i ∈ V, (left x r i).Sublist (row x i)
  limit : ∀ e ∈ E, units x f e ≤ 2*capacity x
  labels : ∀ d : Dart, d.1 ∈ E → avail x f d →
    ht x r (tail d) ≤ ht x r (head d)+1 ∧
    (ht x r (head d) < ht x r (tail d) → d ∈ left x r (tail d))

@[simp] theorem ht_zero (x : Settings) (i : ℕ) : ht x .empty i = 0 :=
  by simp [ht,cell,lookup]
@[simp] theorem left_zero (x : Settings) (i : ℕ) : left x .empty i = row x i :=
  by simp [left,cell,lookup]
@[simp] theorem units_zero (x : Settings) (e : Edge) : units x .empty e = capacity x :=
  by simp [units,lookup]

theorem init_valid (x : Settings) (V : Verts) (E : Edges) : Valid x V E .empty .empty := by
  constructor <;> intros <;> simp; omega

theorem at_put {A : Type} {n : ℕ} (t : T A) (y z : A)
    (hi : i < 2^n) (hv : v < 2^n) :
    lookup n (put n t (i,y)) v z = if v = i then y else lookup n t v z := by
  rw [put,lookup,get_set _ _ _ hi hv]
  by_cases he : v = i <;> simp [he,lookup]

variable (g : Layout x V E)
include g

theorem cell_skip (r : Rows) (hi : i ∈ V) (hv : v ∈ V) :
    cell x (skip x r i) v =
      if v = i then (ht x r i,(left x r i).tail) else cell x r v :=
  at_put _ _ _ (g.vertex _ hi) (g.vertex _ hv)

theorem ht_skip (r : Rows) (hi : i ∈ V) (hv : v ∈ V) :
    ht x (skip x r i) v = ht x r v := by
  unfold ht; rw [cell_skip g r hi hv]; split
  · subst v; rfl
  · rfl

theorem left_skip (r : Rows) (hi : i ∈ V) (hv : v ∈ V) :
    left x (skip x r i) v = if v = i then (left x r i).tail else left x r v := by
  unfold left; rw [cell_skip g r hi hv]; split <;> rfl

theorem cell_raise (r : Rows) (hi : i ∈ V) (hv : v ∈ V) :
    cell x (raise x r i) v =
      if v = i then (ht x r i+1,row x i) else cell x r v :=
  at_put _ _ _ (g.vertex _ hi) (g.vertex _ hv)

theorem ht_raise (r : Rows) (hi : i ∈ V) (hv : v ∈ V) :
    ht x (raise x r i) v = if v = i then ht x r i+1 else ht x r v := by
  unfold ht; rw [cell_raise g r hi hv]; split <;> rfl

theorem left_raise (r : Rows) (hi : i ∈ V) (hv : v ∈ V) :
    left x (raise x r i) v = if v = i then row x i else left x r v := by
  unfold left; rw [cell_raise g r hi hv]; split <;> rfl

theorem Valid.skipped (h : Valid x V E r f) (hi : i ∈ V)
    (hl : left x r i = a::p) (hh : ¬enter x r f i a) :
    Valid x V E (skip x r i) f := by
  refine ⟨fun v hv => (ht_skip g r hi hv).trans_le (h.bound _ hv),?_,h.limit,?_⟩
  · intro v hv
    rw [left_skip g r hi hv]
    split
    · subst v; exact (List.tail_sublist _).trans (h.rowOK i hi)
    · exact h.rowOK v hv
  · intro d hd ha
    rw [ht_skip g r hi (g.src d hd),ht_skip g r hi (g.dst d hd),left_skip g r hi (g.src d hd)]
    obtain ⟨hb,he⟩ := h.labels d hd ha
    refine ⟨hb,fun hu => ?_⟩
    split
    · subst i
      have hx := he hu
      rw [hl] at hx ⊢
      rcases List.mem_cons.mp hx with rfl|hx
      · exact (hh (by simp [enter,(g.present _ hd).2,ha,hu.not_ge])).elim
      · exact hx
    · exact he hu

theorem Valid.raised (h : Valid x V E r f) (hi : i ∈ V)
    (hl : left x r i = []) (hh : ht x r i ≤ height x) : Valid x V E (raise x r i) f := by
  refine ⟨?_,?_,h.limit,?_⟩
  · intro v hv
    rw [ht_raise g r hi hv]
    split
    · exact Nat.succ_le_succ hh
    · exact h.bound _ hv
  · intro v hv
    rw [left_raise g r hi hv]
    split
    · subst v; exact List.Sublist.refl _
    · exact h.rowOK _ hv
  · intro d hd ha
    obtain ⟨hb,he⟩ := h.labels d hd ha
    rw [ht_raise g r hi (g.src d hd),ht_raise g r hi (g.dst d hd),left_raise g r hi (g.src d hd)]
    have hu : ht x r (head d) ≤ if head d = i then ht x r i+1 else ht x r (head d) := by
      split
      · next h => rw [h]; omega
      · exact le_rfl
    by_cases et : tail d = i
    · subst i
      rw [if_pos rfl,if_pos rfl]
      have hk : ht x r (tail d) ≤ ht x r (head d) := by
        by_contra! hk
        simpa [hl] using he hk
      exact ⟨Nat.succ_le_succ (hk.trans hu),fun _ => (g.present d hd).1⟩
    · rw [if_neg et,if_neg et]
      exact ⟨hb.trans (Nat.succ_le_succ hu),fun hx => he (hu.trans_lt hx)⟩

end WM.Route
