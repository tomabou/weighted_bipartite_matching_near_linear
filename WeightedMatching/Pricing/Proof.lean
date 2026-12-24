import WeightedMatching.Pricing.Account
namespace WM.Pricing
open Scale Expansion Trie Route
open Route.Repair (ratio logOf)
open Route.Shard (Pile)
noncomputable section

def Good (n : ℕ) (l : Arcs) (q : T ℝ) (A : ℕ) :=
  ∀ y t, 0 ≤ t → score l t (price n q) ≤ (A:ℝ)*score l t y
def expand (n : ℕ) (l : Arcs) (b : Book) (q : T ℝ) := liftPrice n (used n l) b n q
abbrev Static := (Config × Arcs) → T ℝ
def step (g d : ℕ) (F : Static) : Static := fun a =>
  expand (widthH a.1) a.2 (packet g d a.1 a.2) (F (a.1,next g d a.1 a.2))
def static (g d : ℕ) : ℕ → Static
  | 0 => fun _ => .empty
  | j+1 => step g d (static g d j)
def lossAt (c : Config) (g : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => stepLoss c g (lossAt c g j)
structure Setup (c : Config) (g d B : ℕ) : Prop extends Tuned c g d where
  speed : 8*logOf (rule c)*B ≤ ratio (rule c)
  pos : 0 < B

variable {c : Config} {g d B A j : ℕ} {l : Arcs} {u : Pile} {q : T ℝ}

theorem Session.finish (h : Session c g d l u)
    (hh : Good (widthH c) (contract (widthH c) (info g c l u) l) q A) :
    Good (widthH c) l (expand (widthH c) l (info g c l u) q) (stepLoss c g A) := by
  intro y t ht
  let n := widthH c
  let w := costs n l
  let r := groupOf g c l u
  let p := baseline g c l u
  let I := internal (field l) r
  let O := outside (field l) r
  obtain ⟨z,hz,hv⟩ := h.pay y ht
  have hl (E : Route.Edges) (he : E ⊆ field l) :
      residual n w E t y ≤ score l t y :=
    (residual_le n w he ht y).trans_eq (residual_eq h.input.length.le t y)
  have hi : residual n w I t p ≤ ((1+partLoss c g:ℕ):ℝ)*score l t y := by
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    apply le_trans (same_part n w (field l) t p z r).ge
    apply (residual_change n w I ht p y z r).trans
    refine add_le_add (hl _ (internal_sub _ _)) (le_trans ?_ hz)
    exact Finset.sum_le_sum_of_subset_of_nonneg (internal_sub _ _) fun _ _ _ =>
      add_nonneg (rho_nonneg ht _) (rho_nonneg ht _)
  have ho : score (contract n (info g c l u) l) t z ≤ ((1+allowance c g:ℕ):ℝ)*score l t y := by
    rw [contract_score h.input.length.le,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (residual_change n w O ht p y z r).trans (add_le_add (hl _ (outside_sub _ _)) hv)
  rw [expand,score_lift h.input.fits,stepLoss,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]
  exact add_le_add hi ((hh z t ht).trans (mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg _)))

theorem Setup.decrease (h : Setup c g d B) (hl : Input c l) (hs : l.length < B^(j+1)) :
    (next g d c l).length < B^j := by
  let m := (next g d c l).length
  have hd : ratio (rule c)*m ≤ 8*logOf (rule c)*l.length :=
    (hl.session h.toTuned).drop
  have hp : 2 ≤ logOf (rule c) := h.params.game.log
  have hh := (Nat.mul_le_mul_right m h.speed).trans hd
  rw [mul_assoc (8*logOf _) B] at hh
  have hm := Nat.le_of_mul_le_mul_left hh (by omega)
  rw [pow_succ'] at hs
  exact Nat.lt_of_mul_lt_mul_left (hm.trans_lt hs)

theorem Setup.correct (h : Setup c g d B) (hl : Input c l) (hs : l.length < B^j) :
    Good (widthH c) l (static g d j (c,l)) (lossAt c g j) := by
  induction j generalizing l with
  | zero =>
    have he := List.length_eq_zero_iff.mp (show l.length = 0 by rw [pow_zero] at hs; omega)
    subst l; intro y t ht; simp [score,Protect.error]
  | succ j ih =>
    have hu := hl.session h.toTuned
    exact hu.finish (ih hu.following (h.decrease hl hs))

end
end WM.Pricing
