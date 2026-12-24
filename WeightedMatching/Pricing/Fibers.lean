import WeightedMatching.Pricing.Median
namespace WM.Pricing
open Machine Trie Finset

variable {A B M : Type} {n : ℕ} {f : A → ℕ} {g : B → ℕ} {l : List A} {u : List B}

theorem sum_flatMap [AddMonoid M] (h : B → M) (s : A → List B) (l : List A) :
    ((l.flatMap s).map h).sum = (l.map fun x => ((s x).map h).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem fibers (f : A → ℕ) (hg : (u.map g).Nodup) (hm : ∀ a ∈ l, f a ∈ u.map g) :
    (u.flatMap fun b => segment f l (g b)).Perm l := by
  classical
  rw [List.perm_iff_count]
  intro a
  rw [List.count_flatMap]
  have he (b : B) : (segment f l (g b)).count a = if f a = g b then l.count a else 0 := by
    split
    · next h => exact List.count_filter (decide_eq_true h)
    · next h => exact List.count_eq_zero_of_not_mem fun ha => h (of_decide_eq_true (List.mem_filter.mp ha).2)
  have hx : (u.map (List.count a ∘ (fun b => segment f l (g b)))).sum =
      ((u.map g).map fun j => if f a = j then l.count a else 0).sum := by
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun b _ => he b)
  rw [hx,← List.sum_toFinset _ hg,Finset.sum_ite_eq]; simp only [List.mem_toFinset]
  by_cases ha : a ∈ l
  · rw [if_pos (hm a ha)]
  · simp [List.count_eq_zero_of_not_mem ha]

theorem representatives (h : Bounded n f l) :
    (unique n f l).Sublist l ∧ ((unique n f l).map f).Nodup ∧
    (∀ a ∈ l, f a ∈ (unique n f l).map f) :=
  ⟨(state h).1,(state h).2.1,fun _ ha =>
    ((state h).2.2 _ (h _ ha)).2.mpr (List.mem_map_of_mem ha)⟩

theorem group_perm (h : Bounded n f l) :
    ((unique n f l).flatMap fun e => bucket n (group n f l) (f e)).Perm l := by
  obtain ⟨hu,hk,hm⟩ := representatives h
  have he : ((unique n f l).flatMap fun e => bucket n (group n f l) (f e)) =
      ((unique n f l).flatMap fun e => segment f l (f e)) := by
    exact List.flatMap_congr fun e he => bucket_group h (h e (hu.subset he))
  rw [he]; exact fibers f hk hm

theorem pair_lt {i j : ℕ} (hi : i < 2^n) (hj : j < 2^n) : i*2^n+j < 2^(n+n) := by
  rw [pow_add]
  exact (Nat.add_lt_add_left hj _).trans_le (by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi)

theorem pair_inj {i j a b : ℕ} (hj : j < 2^n) (hb : b < 2^n)
    (h : i*2^n+j = a*2^n+b) : i = a ∧ j = b := by
  have he : i=a := by
    rcases lt_trichotomy i a with hl|he|hl
    · have := Nat.mul_le_mul_right (2^n) (show i+1 ≤ a from hl)
      rw [Nat.succ_mul] at this; omega
    · exact he
    · have := Nat.mul_le_mul_right (2^n) (show a+1 ≤ i from hl)
      rw [Nat.succ_mul] at this; omega
  subst i; exact ⟨rfl,Nat.add_left_cancel h⟩

end WM.Pricing
