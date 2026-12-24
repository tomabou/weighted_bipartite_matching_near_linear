import WeightedMatching.Game.Peak
namespace WM.Route.Game
open Finset

def nodes (a : Arena) := a.1.2.1
def width (x : Env) := 2^groups x
def pieces (x : Env) := width x ^ 2

abbrev Certificate := List ℕ × List ℕ
abbrev Verdict := Certificate ⊕ List ℕ

structure Common (x : Env) (a : Arena) : Prop where
  ok : FieldOK a
  fit : Trie.Fits (bits x) (nodes a)
  nodup : (nodes a).Nodup
  pos : 0 < (nodes a).length
  limit : (nodes a).length < 2^lg x
  log : 2 ≤ lg x
  congestion_eq : congestion a = Game.load x
  groups : 32 ≤ width x
  paid : jump x ≤ rate x

structure Win (x : Env) (a : Arena) (v : Certificate) : Prop where
  sub : v.1.toFinset ⊆ verts a
  nodup : v.1.Nodup
  many : 9*(nodes a).length ≤ 10*v.1.length
  few : flag a v.1.toFinset (2*rounds x) v.2
  bound : ∀ S, side v.1.toFinset S ≤ rate x*Cut.cut (net a) S + rate x*count v.2.toFinset S

def TrialOK (x : Env) (a : Arena) (o : Verdict) := o.elim (Win x a) (Separated a)
def short (a : Arena) (p : ℕ × ℕ) : Task := (a,p.1,(nodes a).take p.2)
def attach (a : Arena) (n : ℕ) (t : Slice) : Verdict :=
  (exchange a [lastPair (nodes a) n]).elim
    (fun r => .inl (nodes a,Greedy.all r ++ t.2)) Sum.inr

def little (a : Arena) (p : ℕ × ℕ) : Verdict :=
  (partition (short a p)).elim (attach a p.2) Sum.inr
def smallTrial (a : Arena) := little a (peak (nodes a).length)

variable {x : Env} {a : Arena} {t : Slice} {r : Greedy.Requests} {i j : ℕ}
  {z : List ℕ} {V : Verts}

theorem rounds_pos (x : Env) : 0 < rounds x := Nat.succ_pos _
theorem lg_rounds (x : Env) : lg x < rounds x := by unfold rounds; omega

theorem Common.positive (h : Common x a) : 0 < load x := by
  have := h.log
  unfold load; positivity

theorem Common.ratio (h : Common x a) :
    0 < rate (child x) ∧ rate (child x)*jump x ≤ rate x := by
  have := h.positive
  have := rounds_pos x
  have hi : 0 < jump x := by unfold jump; positivity
  exact ⟨(Nat.le_div_iff_mul_le hi).mpr (by simpa using h.paid),
    Nat.div_mul_le_self _ _⟩

theorem Common.pay (h : Common x a) (z : List ℕ) (S : Verts)
    (hi : i*load x ≤ rate x) :
    i*charge a z S ≤ rate x*Cut.cut (net a) S + rate x*count z.toFinset S := by
  unfold charge allowance
  rw [mul_add,← mul_assoc,h.congestion_eq]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hi)
    (Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right i h.positive).trans hi))

theorem flag.mono (h : flag a V i z) (hi : i ≤ j) : flag a V j z :=
  ⟨h.1,h.2.trans (Nat.mul_le_mul_right _ hi)⟩

theorem Common.small (h : Common x a) :
    let p := peak (nodes a).length
    Suitable (short a p) 1 ∧ p.1 < lg x ∧ (nodes a).length ≤ 2*p.2 ∧
      p.2 ≤ (nodes a).length := by
  dsimp only
  rw [peak_eq h.pos]
  obtain ⟨ha,hb,hc⟩ := log_two h.pos h.limit
  refine ⟨⟨h.ok,(part_mem _ _).1,h.nodup.take,?_⟩,ha,hc.le,hb⟩
  simp only [short,List.length_take,min_eq_left hb,mul_one]

theorem finish_short {p : ℕ × ℕ} (h : Common x a)
    (hp : p.1 < lg x) (hl : (nodes a).length ≤ 2*p.2)
    (hs : Sliced (short a p) 1 p.1 t) (hr : Filled a [lastPair (nodes a) p.2] r) :
    Win x a (nodes a, Greedy.all r ++ t.2) := by
  have ht : flag a (verts a) p.1 t.2 := ⟨hs.small.1.trans (part_mem _ _).1,hs.small.2⟩
  have hi := hp.trans (lg_rounds x)
  refine ⟨Subset.rfl,h.nodup,by dsimp; omega,(ht.add (hr.flag (last_inside _ _))).mono
    (by omega),?_⟩
  intro S
  have hb := last_charge h.nodup hl hr S
  have he := hs.size
  simp only [short,Nat.sub_self,pow_zero,mul_one] at he
  have ha := hs.bound S
  rw [one_zero he,zero_add] at ha
  obtain ⟨hj,hk⟩ := charge_add a t.2 (Greedy.all r) S
  apply le_trans _ (h.pay _ _ (i := 2*p.1+1)
    ((Nat.mul_le_mul_right _ (show 2*p.1+1 ≤ 16*rounds x by omega)).trans h.paid))
  dsimp only [short] at ha ⊢
  have := ha.trans (Nat.mul_le_mul_left _ hk)
  rw [add_mul,one_mul,mul_assoc]; omega

end WM.Route.Game
