import WeightedMatching.Greedy.PeelTime

/-! Iteration of edge-disjoint passes. The charge for a channel is
one per pass, irrespective of the number of groups. -/
namespace WM.Route.Greedy
open Cut Finset

abbrev Outcome := Requests ⊕ List ℕ
abbrev Config := Area × ℕ × ℕ × List Pair

def init (l : List Pair) : Requests := l.map fun p => (p,[])
def items (l : List Pair) := l.flatMap fun p => p.1 ++ p.2
def stage (x : Area) : Stage :=
  ((x.1.1,x.1.2.2+x.1.2.2,x.2.1.length),x.2.2)
def leftover (x : Area) (t : Result) : Area := (x.1,x.2.1,t.1)
def factor (x : Area) := price x.1.2.1 (x.1.2.2+x.1.2.2)+1
def rest (o : Outcome) := o.elim demand (fun _ => 0)

def decideNext (x : Area) (z i : ℕ) (t : Result) : Outcome :=
  let r := remaining t.2
  let u := demand r
  if decide (u ≤ z) then .inl r
  else if decide (factor x*(i-u) ≤ u) then .inr (peel (leftover x t) t.2) else .inl r

def turn (x : Area) (z : ℕ) (r : Requests) : Outcome :=
  let i := demand r
  if decide (i ≤ z) then .inl r else decideNext x z i (batch (stage x) r)

def tick (x : Area) (z : ℕ) (o : Outcome) : Outcome :=
  o.elim (turn x z) Sum.inr

def solve (a : Config) :=
  (tick a.1 a.2.2.1)^[factor a.1*a.2.1] (.inl (init a.2.2.2))

def Safe (x : Area) (pairs : List Pair) (z c : ℕ) (o : Outcome) : Prop :=
  o.elim (Served x.2.1.toFinset x.2.2.toFinset (x.1.2.2+x.1.2.2) c pairs)
    (Large x.2.1.toFinset x.2.2.toFinset x.1.2.1 z)

structure Good (V : Verts) (l : List Pair) : Prop where
  ordered : ∀ a ∈ l, a.1.length ≤ a.2.length
  nodup : (items l).Nodup
  inside : ∀ v ∈ items l, v ∈ V

variable {x : Area} {D k z c q : ℕ} {r : Requests} {pairs : List Pair} {o : Outcome}

theorem geometric {A : Type} (f : A → A) (m : A → ℕ) (q k z : ℕ) (hq : 0 < q)
    (h : ∀ a, m (f a) ≤ m a ∧ (z < m (f a) → m (f a)+q*m (f a) ≤ q*m a))
    (a : A) (ha : m a < 2^k) : m (f^[q*k] a) ≤ z := by
  let x := fun i => m (f^[q*k-i] a)
  have he : x 0 = m (f^[q*k] a) := rfl
  have hx : Monotone x := by
    refine monotone_nat_of_le_succ fun i => ?_
    by_cases hi : i < q*k
    · unfold x
      rw [show q*k-i = (q*k-(i+1))+1 by omega,Function.iterate_succ_apply']
      exact (h _).1
    · unfold x
      rw [show q*k-i = q*k-(i+1) by omega]
  by_contra! hn
  have ht := multiply x hx q k hq (by
    intro i hi
    have hh := hn.trans_le (hx (Nat.zero_le i))
    unfold x at hh ⊢
    rw [show q*k-i = (q*k-(i+1))+1 by omega,Function.iterate_succ_apply'] at hh ⊢
    exact (h _).2 hh)
  have hm : 2^k ≤ x (q*k) := (Nat.le_mul_of_pos_right _ (he.symm ▸ Nat.zero_lt_of_lt hn)).trans ht
  simp only [x,Nat.sub_self,Function.iterate_zero_apply] at hm
  omega

theorem tick_work (x : Area) (z : ℕ) (o : Outcome) :
    rest (tick x z o) ≤ rest o ∧
      (z < rest (tick x z o) → rest (tick x z o)+factor x*rest (tick x z o) ≤ factor x*rest o) := by
  cases o with
  | inr => simp [tick,rest]
  | inl r =>
    simp only [tick,Sum.elim,turn,decideNext,rest,decide_eq_true_eq]
    generalize remaining _ = s
    split
    · simp only; omega
    · split
      · simp only; omega
      · split
        · simp only; omega
        · next h =>
          have hl : demand s ≤ demand r := by
            by_contra! hn
            rw [Nat.sub_eq_zero_of_le hn.le,mul_zero] at h; omega
          have he := congrArg (fun i => factor x*i) (Nat.sub_add_cancel hl)
          dsimp only at he
          rw [Nat.mul_add] at he
          simp only; omega

theorem init_safe (h : Good x.2.1.toFinset pairs) (z : ℕ) :
    Safe x pairs z 0 (.inl (init pairs)) := by
  have he : logs (init pairs) = [] := by simp [logs,init]
  refine ⟨⟨?_,?_⟩,?_,by simp [he],by simp [he,joined,crossing]⟩
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    have hs : a.1 ++ a.2 ⊆ items pairs := fun _ hv => List.mem_flatMap.mpr ⟨a,ha,hv⟩
    have hn : (a.1 ++ a.2).Nodup := by
      obtain ⟨l,t,ht⟩ := List.append_of_mem ha
      have := h.nodup
      rw [items,ht,List.flatMap_append,List.flatMap_cons] at this
      exact (List.nodup_append.mp (List.nodup_append.mp this).2.1).1
    exact ⟨h.ordered _ ha,hn,fun _ hv => h.inside _ (hs hv)⟩
  · have hm : all (init pairs) = items pairs := by
      unfold all init items
      rw [List.flatMap_map]; rfl
    rw [hm]; exact h.nodup
  · clear he h
    induction pairs with
    | nil => exact .nil
    | cons a l ih =>
      exact .cons ⟨by simp [starts],by simp [ends]⟩ ih

theorem safe_tick (g : Ground x D k) (h : Safe x pairs z c o) :
    Safe x pairs z (c+1) (tick x z o) := by
  cases o with
  | inr => exact h
  | inl r =>
    change Served _ _ _ c pairs r at h
    have hp : Pass x.1.1 (x.1.2.2+x.1.2.2) x.2.1.toFinset x.2.2 r (batch (stage x) r) :=
      passed g.graph h.1.legal (List.toFinset_card_le _) _
    have ht := hp.served h
    simp only [tick,Sum.elim,turn,decideNext,decide_eq_true_eq]
    split
    · exact ⟨h.1,h.2.1,h.2.2.1,fun e => (h.2.2.2 e).trans (Nat.le_succ _)⟩
    · next hi =>
      split
      · exact ht
      · next hu =>
        split
        · next hc =>
          apply Pass.large g hp h.1 (lt_of_not_ge hu)
          rw [← consume hp.advance,Nat.add_sub_cancel_left] at hc
          exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hc
        · exact ht

theorem correct (g : Ground x D k) (h : Good x.2.1.toFinset pairs) (z : ℕ) :
    let o := solve (x,k,z,pairs)
    Safe x pairs z (factor x*k) o ∧ rest o ≤ z := by
  have hs : ∀ i, Safe x pairs z i ((tick x z)^[i] (.inl (init pairs))) := by
    intro i
    induction i with
    | zero => exact init_safe h z
    | succ i ih => rw [Function.iterate_succ_apply']; exact safe_tick g ih
  have hl : demand (init pairs) < 2^k := by
    have ha : Admissible x.2.1.toFinset (init pairs) := (show Served _ _ _ _ _ _ from init_safe h z).1
    have := ha.half
    have hh := g.range.bound
    rw [volume_unit] at hh; omega
  exact ⟨hs _,geometric _ _ _ k z (Nat.succ_pos _) (tick_work x z) _ hl⟩

end WM.Route.Greedy
