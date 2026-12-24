import WeightedMatching.Game.Small
namespace WM.Route.Game
open Finset

def groupSize (x : Env) (a : Arena) := 2*((nodes a).length/(2*width x))
def broad (x : Env) (a : Arena) : Task :=
  (a,groups x,(nodes a).take (width x*groupSize x a))

def close (u z : List ℕ) (o : Session) : Verdict :=
  o.elim (fun t => .inl (u,t.2++z)) Sum.inr
def combine (F : Finder) (x : Env) (u : Task) (t : Slice) : Verdict :=
  close u.2.2 t.2 (meet F ((child x,u.1),t.1))
def wide (F : Finder) (x : Env) (u : Task) : Verdict :=
  (partition u).elim (combine F x u) Sum.inr
def bigTrial (F : Finder) (y : Room) := wide F y.1 (broad y.1 y.2)
def trial (F : Finder) (y : Room) :=
  if decide ((nodes y.2).length ≤ pieces y.1) then smallTrial y.2 else bigTrial F y

structure Wide (x : Env) (a : Arena) (b : ℕ) (u : Task) (m : ℕ) : Prop where
  common : Common x a
  same : u.1 = a
  power : u.2.1 = groups x
  valid : Suitable u m
  even : 2*(m/2) = m
  pos : 2 ≤ m
  limit : m ≤ b
  size : u.2.2.length ≤ (nodes a).length
  enough : 9*(nodes a).length ≤ 10*u.2.2.length

variable {x : Env} {a : Arena} {b c m : ℕ} {u : Task} {t : Slice}
  {fs : Frames} {z : List ℕ} {w : List ℕ}

theorem roundDiv {n B : ℕ} (h : 32 ≤ B) (hn : B^2 < n) :
    let q := 2*(n/(2*B))
    2 ≤ q ∧ B*q ≤ n ∧ 9*n ≤ 10*(B*q) := by
  have hu := Nat.mul_le_mul_right B h
  rw [pow_two] at hn
  have hp : 0 < 2*B := by omega
  have hh : 1 ≤ n/(2*B) := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hl := Nat.mul_div_le n (2*B)
  have ht := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (n/(2*B)))
  rw [Nat.succ_mul,mul_comm (n/(2*B))] at ht
  dsimp only
  rw [← mul_assoc,mul_comm B 2]
  omega

theorem Common.big (h : Common x a) (hn : pieces x < (nodes a).length)
    (hb : (nodes a).length ≤ width x*b) : Wide x a b (broad x a) (groupSize x a) := by
  obtain ⟨hp,hl,hs⟩ := roundDiv h.groups hn
  have he : (broad x a).2.2.length = width x*groupSize x a :=
    (List.length_take).trans (min_eq_left hl)
  refine ⟨h,rfl,rfl,⟨h.ok,(part_mem _ _).1,h.nodup.take,he⟩,?_,hp,?_,
    he.le.trans hl,by rw [he]; exact hs⟩
  · unfold groupSize; omega
  · exact Nat.le_of_mul_le_mul_left (hl.trans hb) (by have := h.groups; omega)

theorem Wide.lower (h : Wide x a b u m) :
    m ≤ u.2.2.length ∧ 2^u.2.1 ≤ u.2.2.length := by
  rw [h.valid.len]
  exact ⟨Nat.le_mul_of_pos_left _ (by positivity),
    Nat.le_mul_of_pos_right _ (by have := h.pos; omega)⟩

theorem Wide.depth (h : Wide x a b u m) : u.2.1 < lg x :=
  (Nat.pow_lt_pow_iff_right (show 1 < (2:ℕ) by decide)).mp
    ((h.lower.2.trans h.size).trans_lt h.common.limit)

theorem Wide.members (h : Wide x a b u m) (hs : Sliced u m u.2.1 t) :
    PartnersOK (child x) b t.1 ∧ Grouped (verts u.1) t.1 := by
  have hg := hs.grouped h.valid
  refine ⟨?_,hg⟩
  intro w hw
  have he := hs.size w hw
  rw [Nat.sub_self,pow_zero,one_mul] at he
  have hf : Trie.Fits (bits x) w := by
    intro v hv
    have ht := hg.2 (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨w,hw,hv⟩))
    rw [h.same] at ht
    exact h.common.fit _ (List.mem_toFinset.mp ht)
  refine ⟨⟨hf,hg.nodup hw,?_,he.ge.trans' h.pos,?_,h.common.log⟩,he.le.trans h.limit⟩
  · rw [he]; exact h.even
  · rw [he]
    exact (h.lower.1.trans h.size).trans_lt h.common.limit

theorem Wide.win (h : Wide x a b u m) (hs : Sliced u m u.2.1 t)
    (hr : Batch u.1 (child x) b (rounds (child x)) t.1 fs z) :
    Win x a (u.2.2,z++t.2) := by
  have hl := h.depth.trans (lg_rounds x)
  have hx := h.common
  have hp := hx.ratio.1
  refine ⟨h.same ▸ h.valid.sub,h.valid.nodup,h.enough,?_,?_⟩
  · have ht : flag u.1 t.1.flatten.toFinset (rounds x) z := hr.small
    rw [hs.flat,h.same] at ht
    have hw := hs.small; rw [h.same] at hw
    refine ⟨by rw [List.toFinset_append]; exact union_subset ht.1 hw.1,?_⟩
    dsimp only
    rw [List.length_append,two_mul,add_mul]
    exact Nat.add_le_add ht.2 (hw.mono hl.le).2
  · intro S
    let L := rate (child x)
    have ht := finish hr S
    change total t.1 S ≤ 4*L*(rounds x*charge u.1 z S) at ht
    have ha := hs.bound S
    obtain ⟨he,hz⟩ := charge_add u.1 t.2 z S
    have hu := Nat.mul_le_mul_left u.2.1 hz
    have hv := ht.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he))
    have hr' := Nat.le_mul_of_pos_left (rounds x) hp
    have hw : u.2.1+4*L*rounds x ≤ L*(16*rounds x) := by
      change rounds x ≤ L*rounds x at hr'
      ring_nf at *; omega
    apply le_trans _ (hx.pay _ _ (i := L*(16*rounds x))
      (by rw [mul_assoc]; exact hx.ratio.2))
    dsimp only
    rw [← h.same]
    apply le_trans _ (Nat.mul_le_mul_right _ hw)
    rw [add_mul,mul_assoc (4*L)]; omega

end WM.Route.Game
