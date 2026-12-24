import WeightedMatching.Node.Snapshot

/-! The local maximum. Only nodes of positive denominator have a queue entry. -/
namespace WM.Priority
open Node (Packet denom numerator)
open Canopy (Stack)
open Trie (get better Built summary)
open Atlas (Chart chart)
noncomputable section

abbrev Bid := ℕ × ℝ × ℝ
abbrev Queue := Trie.T Bid
def offer (u : ℕ) (p : Packet) : Option Bid :=
  if decide (denom p ≤ 0) then none else some (u,numerator p,denom p)
def score (a : Bid) : ℝ :=
  if decide (a.2.2 ≤ 0) then 0 else |a.2.1|/a.2.2
def cmp (a : Bid × Bid) := decide (score a.2 ≤ score a.1)
def push (n h : ℕ) (x : Stack) (t : Queue) (u : ℕ) :=
  Trie.set (better cmp) (Atlas.next n) t u (offer u (Node.inspect n h x u).1)
def refresh (n h : ℕ) (x : Stack) (t : Queue) (l : List ℕ) := l.foldl (push n h x) t
def bid (C : Chart) (u : ℕ) := (u,numerator (C.packet u),denom (C.packet u))
def entry (C : Chart) (u : ℕ) := if u ∈ C.nodes then offer u (C.packet u) else none

structure Valid (C : Chart) (t : Queue) : Prop where
  built : Built (better cmp) (Atlas.next C.n) t
  read : ∀ i < 2^Atlas.next C.n, get (Atlas.next C.n) t i=entry C i
  room : C.top < 2^Atlas.next C.n

variable {C K : Chart} {x y : Stack} {t : Queue} {u n h : ℕ} {l : List ℕ} {a : Bid}
  {w : Notify.Log}

theorem comparison (a b : Bid) : cmp (a,b) ↔ score b ≤ score a := decide_eq_true_iff
theorem score_eq (a : Bid) (h : 0<a.2.2) : score a=|a.2.1|/a.2.2 := by simp [score,not_le.mpr h]
theorem initial (B : Layer.Base) (D n k : ℕ) (g : Save.Gains) (vs : List ℕ)
    (hr : Atlas.root (Canopy.height D) n<2^Atlas.next n) :
    Valid (chart B D n k (Track.Scene.initial B g) (Canopy.seed vs)) .empty := by
  refine ⟨Trie.built_empty rfl _,?_,hr⟩
  intro i _
  rw [Trie.get_empty,entry]
  split
  · simp [offer,(Node.initial B n k D g vs i).2.2]
  · rfl

theorem Valid.mem (h : Valid C t) (ha : summary t=some a) :
    a.1 ∈ C.nodes ∧ 0<a.2.2 ∧ a=bid C a.1 := by
  obtain ⟨i,hi,he⟩ := h.built.mem (fun _ _ => Trie.select_mem _ _ _) ha
  rw [h.read _ hi,entry] at he
  split at he
  · next hm =>
    simp only [offer,decide_eq_true_eq] at he
    split at he
    · contradiction
    · next hp => cases he; exact ⟨hm,lt_of_not_ge hp,rfl⟩
  · contradiction

theorem Valid.optimal (h : Valid C t) (hu : u ∈ C.nodes) (hp : 0<denom (C.packet u)) :
    ∃ a, summary t=some a ∧ |numerator (C.packet u)| *a.2.2 ≤ |a.2.1| *denom (C.packet u) := by
  have he : get (Atlas.next C.n) t u=some (bid C u) := by
    rw [h.read _ ((Finset.mem_range.mp hu).trans h.room)]
    simp [entry,hu,offer,bid,not_le.mpr hp]
  obtain ⟨a,ha,hle⟩ := h.built.optimal comparison he
  have hh := (h.mem ha).2.1
  rw [score_eq _ hp,score_eq _ hh] at hle
  exact ⟨a,ha,(div_le_div_iff₀ hp hh).mp hle⟩

theorem built (hx : Built (better cmp) (Atlas.next n) t) (h : ℕ) (x : Stack) (l : List ℕ) :
    Built (better cmp) (Atlas.next n) (refresh n h x t l) := by
  induction l generalizing t with
  | nil => exact hx
  | cons u l ih => exact ih (hx.set u _)

theorem read (hf : Trie.Fits (Atlas.next n) l) (hu : u<2^Atlas.next n) (t : Queue)
    (h : ℕ) (x : Stack) : get (Atlas.next n) (refresh n h x t l) u=
    if u ∈ l then offer u (Node.inspect n h x u).1 else get (Atlas.next n) t u := by
  induction l generalizing t with
  | nil => simp [refresh]
  | cons v l ih =>
    change get _ (refresh n h x (push n h x t v) l) _=_
    rw [ih (fun _ hm => hf _ (List.mem_cons_of_mem v hm)),push,
      Trie.get_set _ _ _ (hf v List.mem_cons_self) hu]
    by_cases he : u=v
    · subst u; simp
    · simp [he]

theorem update (hr : Node.Revision C K x y w) (ht : Valid C t) :
    Valid K (refresh C.n C.h y t w.2.1) := by
  refine ⟨by rw [hr.n]; exact built ht.built ..,?_,by rw [hr.n,hr.top]; exact ht.room⟩
  rw [hr.n]; intro i hi
  have hf : Trie.Fits (Atlas.next C.n) w.2.1 := fun _ hm => hr.short (hr.frame.valid.rows _ hm)
  rw [read hf hi,ht.read _ hi,entry,entry,hr.nodes]
  by_cases hm : i ∈ w.2.1
  · have hu : i ∈ C.nodes := hr.frame.valid.rows _ hm
    rw [if_pos hm,hr.at_new hu,if_pos hu]; rfl
  rw [if_neg hm]
  split
  · next hu => rw [hr.frame.packet _ hu hm]
  · rfl

end
end WM.Priority
