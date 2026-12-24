import WeightedMatching.Robust.Common

/-! Unit-capacity parallel copies (§6.3). The copy counts are found by
an arithmetic loop with N/k + 1 iterations per edge. -/
namespace WM.Robust
open Machine Scale Lift Expansion

variable {ι V W : Type}
def more [LinearOrder W] [Add W] (a ν : W) (x : ℕ × W) :=
  if decide (a ≤ x.2) then x else (x.1+1,x.2+ν)

def copies [Zero W] [Add W] [LinearOrder W] (a ν : W) (m : ℕ) :=
  ((more a ν)^[m] (0,0)).1

namespace P
open Machine.Code
variable [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def copies : Code W (fun x : W × W × ℕ => Robust.copies x.1 x.2.1 x.2.2) :=
  (times (A := ℕ × W) arg.snd.snd ((atom .zeroI).pair (atom .zero))
    (branch (arg.fst.fst.binary arg.snd.snd .le) arg.snd
      ((arg.snd.fst.binary (atom .oneI) .plusI).pair (arg.snd.snd.binary arg.fst.snd.fst .plus)))).fst

theorem copies_time (a ν : W) (m : ℕ) : copies.time (a,ν,m) ≤ 53*m+19 := by
  unfold copies
  rw [fst,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (times_le _ _ _ _ 46 ?_) _) _)
  · scalar_time; omega
  · intro x; scalar_time; split <;> omega

end P

noncomputable section

def repeatNet (G : Net ι V) (r : ι → ℕ) : Net (Σ _ : ι, ℕ) V where
  E := G.E.sigma fun e => Finset.range (r e)
  D := ⟨fun e => G.D.tail e.1,fun e => G.D.head e.1⟩
  c := fun e => G.c e.1
  w := fun _ => 1

def approximation (G : Net ι V) (A : ℝ) (p : Vec V) :=
  ∀ (y : Vec V) t, 0 < t → err G t p ≤ A * err G t y

theorem count_spec {a ν : ℝ} (ha : 0 ≤ a) (hν : 0 ≤ ν) (m : ℕ) :
    let r := (more a ν)^[m] (0,0)
    r.1 ≤ m ∧ r.2 = r.1*ν ∧ r.2 ≤ a+ν ∧ (a ≤ r.2 ∨ r.1=m) := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,le_refl,or_true,true_and]
    exact ⟨add_nonneg ha hν,trivial⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    dsimp only at ih ⊢
    obtain ⟨hc,hv,hr,hh⟩ := ih
    generalize (more a ν)^[m] (0,0) = q at *
    unfold more
    simp only [decide_eq_true_eq]
    split
    · rename_i h
      exact ⟨by omega,hv,hr,.inl h⟩
    · rename_i h
      exact ⟨by omega,by push_cast; rw [hv]; ring,
        add_le_add (le_of_not_ge h) le_rfl,.inr (congrArg Nat.succ (hh.resolve_left h))⟩

theorem copies_spec {a ν : ℝ} {m : ℕ} (ha : 0 ≤ a) (hν : 0 ≤ ν) (h : a ≤ m*ν) :
    copies a ν m ≤ m ∧ a ≤ (copies a ν m:ℝ)*ν ∧ (copies a ν m:ℝ)*ν ≤ a+ν := by
  obtain ⟨hc,hv,hr,hh⟩ := count_spec ha hν m
  unfold copies
  rw [← hv]
  refine ⟨hc,?_,hr⟩
  rcases hh with hh|hh
  · exact hh
  · rwa [hv,hh]

theorem enough {N k : ℕ} (hk : 0 < k) (hn : k ≤ N) :
    1 ≤ ((N/k+1:ℕ):ℝ) * ((k:ℝ)/N) := by
  have h : N ≤ (N/k+1)*k := (show N < N/k*k+k from Nat.lt_div_mul_add hk).le.trans_eq (by ring)
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast hk.trans_le hn : (0:ℝ) < N),one_mul]
  exact_mod_cast h

theorem copied_error (G : Net ι V) (r : ι → ℕ) (t : ℝ) (p : Vec V) :
    err (repeatNet G r) t p = ∑ e ∈ G.E, (r e:ℝ)*rho t (G.res p e) := by
  simp only [err,errors,repeatNet,Net.res,Tree.Ends.B,Finset.sum_sigma,one_mul,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]

end
end WM.Robust
