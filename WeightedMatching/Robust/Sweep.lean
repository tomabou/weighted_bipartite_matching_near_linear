import WeightedMatching.Sorting.Sort
import WeightedMatching.Robust.Common

/-! Minimizing a step function. Equal event times are treated as one
instant, so no unreachable intermediate value is compared. -/
namespace WM.Robust.Events
open Machine Machine.Code
variable {W : Type}
abbrev Event (W : Type) := W × W
abbrev Acc (W : Type) := W × W × W

def earlier [LinearOrder W] (a b : Event W) := decide (a.1 ≤ b.1)
def push [Zero W] [Add W] [LinearOrder W] (a : Event W) (s : Acc W) : Acc W :=
  if decide (s.1 ≤ a.1) || !(decide (0 ≤ s.2.2)) then
    (a.1,s.2.1,a.2+s.2.2)
  else (a.1,a)

def sweep [Zero W] [Add W] [LinearOrder W] (L : W) (l : List (Event W)) :=
  l.foldr push (L,L,0)

def best [Zero W] [Add W] [LinearOrder W] (n : ℕ) (L : W) (l : List (Event W)) :=
  (sweep L ((0,0)::Sorting.sort earlier n l)).2.1

noncomputable section

def amount (l : List (Event ℝ)) (x : ℝ) :=
  (l.map fun a => if a.1 ≤ x then a.2 else 0).sum

theorem amount_cons (a : Event ℝ) (l : List (Event ℝ)) (x : ℝ) :
    amount (a::l) x = (if a.1 ≤ x then a.2 else 0) + amount l x := rfl

theorem amount_perm {l r : List (Event ℝ)} (h : l.Perm r) (x : ℝ) :
    amount l x = amount r x := (h.map _).sum_eq

theorem amount_none {l : List (Event ℝ)} {x : ℝ} (h : ∀ a ∈ l, x < a.1) :
    amount l x = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [amount_cons,if_neg (h _ List.mem_cons_self).not_ge,ih,add_zero]
    exact fun _ ha => h _ (List.mem_cons_of_mem _ ha)

structure Minimal (l : List (Event ℝ)) (t L : ℝ) (r : Acc ℝ) : Prop where
  first : r.1 = t
  range : t ≤ r.2.1 ∧ r.2.1 < L
  atBest : r.2.2 = amount l r.2.1
  least : ∀ x, t ≤ x → r.2.2 ≤ amount l x

variable {L : ℝ} {a : Event ℝ} {l : List (Event ℝ)}

theorem singleton (ha : a.1 < L) : Minimal [a] a.1 L (sweep L [a]) := by
  have he : sweep L [a] = (a.1,a) := by simp [sweep,push,ha.not_ge]
  rw [he]
  exact ⟨rfl,⟨le_rfl,ha⟩,by simp [amount],fun _ hx => by simp [amount,hx]⟩

theorem step {b : Event ℝ} {r : Acc ℝ} (ha : a.1 ≤ b.1)
    (hl : ∀ u ∈ b::l, b.1 ≤ u.1) (h : Minimal (b::l) b.1 L r) :
    Minimal (a::b::l) a.1 L (push a r) := by
  have hr := h.range
  unfold push
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,
    not_le,h.first]
  split
  · next hh =>
    refine ⟨rfl,⟨ha.trans hr.1,hr.2⟩,?_,?_⟩
    · rw [amount_cons,if_pos (ha.trans hr.1),h.atBest]
    · intro x hx
      rw [amount_cons,if_pos hx]
      apply add_le_add le_rfl
      rcases le_or_gt b.1 x with hb|hb
      · exact h.least x hb
      · rw [amount_none (fun u hu => hb.trans_le (hl _ hu))]
        exact (hh.resolve_left (not_le.mpr (hx.trans_lt hb))).le
  · next hh =>
    have hs := lt_of_not_ge (fun h' => hh (.inl h'))
    have hn : 0 ≤ r.2.2 := le_of_not_gt fun h' => hh (.inr h')
    refine ⟨rfl,⟨le_rfl,ha.trans_lt (hr.1.trans_lt hr.2)⟩,?_,?_⟩
    · rw [amount_cons,if_pos le_rfl,amount_none (fun u hu => hs.trans_le (hl _ hu)),add_zero]
    · intro x hx
      rw [amount_cons,if_pos hx]
      apply le_add_of_nonneg_right
      rcases le_or_gt b.1 x with hb|hb
      · exact hn.trans (h.least _ hb)
      · exact (amount_none (fun u hu => hb.trans_le (hl _ hu))).ge

theorem optimal (hs : (a::l).Pairwise (fun u v => u.1 ≤ v.1))
    (he : ∀ u ∈ a::l, u.1 < L) : Minimal (a::l) a.1 L (sweep L (a::l)) := by
  induction l generalizing a with
  | nil => exact singleton (he _ (by simp))
  | cons b l ih =>
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp hs
    apply step (h _ List.mem_cons_self) _ (ih hs (fun _ hu => he _ (List.mem_cons_of_mem _ hu)))
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact le_rfl
    · exact (List.pairwise_cons.mp hs).1 _ hu

theorem best_spec {n : ℕ} (hn : l.length ≤ 2^n) (hp : 0 < L)
    (he : ∀ u ∈ l, 0 ≤ u.1 ∧ u.1 < L) :
    0 ≤ best n L l ∧ best n L l < L ∧ ∀ x, 0 ≤ x → amount l (best n L l) ≤ amount l x := by
  obtain ⟨h,hs⟩ := Sorting.spec earlier (Sorting.byKey Prod.fst) hn
  have hi := optimal (a := (0,0)) (l := Sorting.sort earlier n l)
    (List.pairwise_cons.mpr ⟨fun u hu => (he u (h.mem_iff.mp hu)).1,
      by simpa only [earlier,decide_eq_true_eq] using hs⟩)
    (L := L) (by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact hp
      · exact (he _ (h.mem_iff.mp hu)).2)
  refine ⟨hi.range.1,hi.range.2,fun x hx => ?_⟩
  have hu := hi.least x hx
  rw [hi.atBest,amount_cons,amount_cons,amount_perm h,amount_perm h] at hu
  simpa only [ite_self,zero_add] using hu

end
end WM.Robust.Events
