import BinaryNear.Trials
import WeightedMatching.Index
import WeightedMatching.Append
import WeightedMatching.ScanInv

/-! Every test is an ordinary list of binary scalar labels. Membership
in the output uses one radix tree built by scanning the output. -/
namespace WM.BinaryNear
open Near Machine Machine.Code
noncomputable section

def testFee (L : ℕ) := 400*(bound L+1)^2 + 250
def singleFee (L c : ℕ) := c + 3000*(L+1)*(2^L+1)
def batchFee (L c : ℕ) := testFee L + (singleFee L c+50)*(bound L*bound L) + 30

namespace P
def bound : Code ℝ BinaryNear.bound :=
  let d := arg.binary (nat 2) .plusI
  let h := (((nat 2).binary d .mulI).binary ((nat 2).binary arg .mulI) .mulI).binary
    (atom .oneI) .plusI
  (nat 2).binary ((nat 4).binary
    ((h.binary (atom .oneI) .plusI).seq (powI 2)) .mulI) .mulI

def residues : Code ℝ (fun x : ℕ × ℕ => (List.range x.1).map fun a => (x.2+1,a)) :=
  (arg.fst.seq range).map ((arg.fst.snd.binary (atom .oneI) .plusI).pair arg.snd)
def tests : Code ℝ BinaryNear.tests := range.flatMap residues
def schedule : Code ℝ (fun L => BinaryNear.tests (BinaryNear.bound L)) := bound.seq tests

def address : Code ℝ (fun x : ℕ × EdgeR => WM.address x.1 x.2) :=
  (arg.snd.snd.fst.binary arg.fst .mulI).binary arg.snd.snd.snd.fst .plusI
def bucket : Code ℝ (fun x : Trial × ℕ => BinaryNear.bucket x.1 x.2) :=
  (arg.snd.binary (arg.fst.fst.binary (arg.snd.binary arg.fst.fst .divI)
    .mulI) .minusI |>.binary arg.fst.snd .eqI).castFun
      (by intro x; simp only [BinaryNear.bucket,Nat.mod_eq_sub_mul_div])
def color : Code ℝ (fun x : (ℕ × Trial) × EdgeR =>
    BinaryNear.color x.1.1 x.1.2 x.2) :=
  branch ((arg.fst.snd.pair ((arg.fst.fst.pair arg.snd).seq address)).seq bucket)
    (atom .one) (atom .zero)
def edit : Code ℝ (fun x : ℝ × EdgeR => BinaryNear.edit x.1 x.2) :=
  arg.snd.fst.pair (arg.snd.snd.fst.pair (arg.snd.snd.snd.fst.pair arg.fst))
def zeros : Code ℝ (fun x : EList => x.map (BinaryNear.edit 0)) :=
  arg.map (((atom .zero).pair arg.snd).seq edit)
def painted : Code ℝ (fun x : (ℕ × Trial) × EList =>
    x.2.map (fun e => BinaryNear.edit (BinaryNear.color x.1.1 x.1.2 e) e)) :=
  arg.snd.map ((((arg.fst.fst.pair arg.snd).seq color).pair arg.snd).seq edit)
def prices : Code ℝ (fun x : (ℕ × Trial) × Split => BinaryNear.prices x.1.1 x.1.2 x.2) :=
  (arg.snd.fst.seq zeros).append ((arg.fst.pair arg.snd.snd).seq painted)

def addresses : Code ℝ (fun x : ℕ × EList => x.2.map (WM.address x.1)) :=
  arg.snd.map ((arg.fst.fst.pair arg.snd).seq address)
def mark : Code ℝ (fun x : (ℕ × ℕ) × EList =>
    Trie.mask (2*x.1.1) (x.2.map (WM.address x.1.2))) :=
  (((nat 2).binary arg.fst.fst .mulI).pair
    ((arg.fst.snd.pair arg.snd).seq addresses)).seq Trie.P.mask

abbrev Context := (ℕ × ℕ) × Trie.Mask
def keepAt : Code ℝ (fun x : Context × EdgeR =>
    BinaryNear.keepAt x.1.1.1 x.1.1.2 x.1.2 x.2) :=
  (((nat 2).binary arg.fst.fst.fst .mulI).pair (arg.fst.snd.pair
    ((arg.fst.fst.snd.pair arg.snd).seq address))).seq Trie.P.member
def filterAt : Code ℝ (fun x : Context × EList =>
    x.2.filter (BinaryNear.keepAt x.1.1.1 x.1.1.2 x.1.2)) :=
  arg.snd.filter ((arg.fst.fst.pair arg.snd).seq keepAt)
def filterPair : Code ℝ (fun x : Context × Split =>
    (x.2.1.filter (BinaryNear.keepAt x.1.1.1 x.1.1.2 x.1.2),
     x.2.2.filter (BinaryNear.keepAt x.1.1.1 x.1.1.2 x.1.2))) :=
  ((arg.fst.pair arg.snd.fst).seq filterAt).pair ((arg.fst.pair arg.snd.snd).seq filterAt)
def retained : Code ℝ (fun x : (ℕ × ℕ) × EList × Split =>
    BinaryNear.retained x.1.1 x.1.2 x.2.1 x.2.2) :=
  ((arg.fst.pair ((arg.fst.pair arg.snd.fst).seq mark)).pair arg.snd.snd).seq filterPair

variable {f : Fixed}
def trial (a : Code ℝ f) : Code ℝ (fun x : (ℕ × ℕ) × Split × Trial =>
    BinaryNear.trial f x.1.1 x.1.2 x.2.1 x.2.2) :=
  let l := ((arg.fst.snd.pair arg.snd.snd).pair arg.snd.fst).seq prices
  let i := (arg.fst.snd.pair arg.fst.snd).pair l
  (arg.fst.pair (((arg.fst.fst.pair i).seq a).pair arg.snd.fst)).seq retained
def batch (a : Code ℝ f) : Code ℝ (fun x : (ℕ × ℕ) × Split =>
    BinaryNear.batch f x.1.1 x.1.2 x.2) :=
  (arg.fst.fst.seq schedule).scan arg.snd ((arg.fst.fst.pair arg.snd).seq (trial a))

theorem bound_time (L : ℕ) : bound.time L ≤ 180 := by
  unfold bound; scalar_time; simp only [nat_time,powI_time]; omega
theorem residues_time (b i : ℕ) : residues.time (b,i) ≤ 120*b+40 := by
  have := range_time (W:=ℝ) b
  unfold residues
  apply le_trans (map_le _ _ _ 30 ?_)
  · scalar_time; rw [List.length_range]; omega
  · intros; scalar_time; omega
theorem tests_time (b : ℕ) : tests.time b ≤ 400*(b+1)^2 := by
  have := range_time (W:=ℝ) b
  unfold tests
  apply le_trans (flatMap_le _ _ _ (120*b+40) b ?_)
  · rw [List.length_range]; ring_nf at *; omega
  · intro i _
    exact ⟨residues_time b i,by simp⟩
theorem schedule_time (L : ℕ) : schedule.time L ≤ testFee L := by
  have := bound_time L
  have := tests_time (BinaryNear.bound L)
  unfold schedule testFee; scalar_time; omega

theorem address_time (q : ℕ) (e : EdgeR) : address.time (q,e) ≤ 40 := by
  unfold address; scalar_time; omega
theorem color_time (q : ℕ) (t : Trial) (e : EdgeR) : color.time ((q,t),e) ≤ 130 := by
  have := address_time q e
  have hb (x : Trial × ℕ) : bucket.time x ≤ 50 := by
    unfold bucket; rw [time_castFun]; scalar_time; omega
  have := hb (t,WM.address q e)
  unfold color; scalar_time; split <;> omega
theorem edit_time (x : ℝ × EdgeR) : edit.time x ≤ 50 := by
  unfold edit; scalar_time; omega
theorem zeros_time (l : EList) : zeros.time l ≤ 120*l.length+8 := by
  unfold zeros
  apply le_trans (map_le _ _ _ 70 ?_)
  · scalar_time; omega
  · intro e _
    have := edit_time (0,e)
    scalar_time; omega
theorem painted_time (q : ℕ) (t : Trial) (l : EList) :
    painted.time ((q,t),l) ≤ 270*l.length+15 := by
  unfold painted
  apply le_trans (map_le _ _ _ 220 ?_)
  · scalar_time; omega
  · intro e _
    have := edit_time (BinaryNear.color q t e,e)
    have := color_time q t e
    scalar_time; omega
theorem prices_time (q : ℕ) (t : Trial) (z : Split) :
    prices.time ((q,t),z) ≤ 270*(all z).length+70 := by
  have := zeros_time z.1
  have := painted_time q t z.2
  unfold prices all
  apply le_trans (append_le _ _ _)
  scalar_time; rw [List.length_map,List.length_append]; omega

theorem addresses_time (q : ℕ) (l : EList) :
    addresses.time (q,l) ≤ 110*l.length+15 := by
  unfold addresses
  apply le_trans (map_le _ _ _ 60 ?_)
  · scalar_time; omega
  · intro e _
    have := address_time q e
    scalar_time; omega

theorem mark_time (L q : ℕ) (l : EList) :
    mark.time ((L,q),l) ≤ (764*L+330)*l.length+70 := by
  have := addresses_time q l
  have ht := Trie.P.mask_time (2*L) (l.map (WM.address q))
  rw [List.length_map] at ht
  unfold mark; scalar_time; rw [nat_time]
  ring_nf at ht ⊢; omega

theorem keepAt_time (L q : ℕ) (d : Trie.Mask) (e : EdgeR) :
    keepAt.time (((L,q),d),e) ≤ 302*L+180 := by
  have := address_time q e
  have := Trie.P.member_time (2*L) d (WM.address q e)
  unfold keepAt; scalar_time; rw [nat_time]; omega

theorem filterAt_time (L q : ℕ) (d : Trie.Mask) (l : EList) :
    filterAt.time (((L,q),d),l) ≤ (302*L+270)*l.length+15 := by
  unfold filterAt
  apply le_trans (filter_le _ _ _ (302*L+210) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro e _
    have := keepAt_time L q d e
    scalar_time; omega

theorem filterPair_time (L q : ℕ) (d : Trie.Mask) (z : Split) :
    filterPair.time (((L,q),d),z) ≤ (302*L+270)*(all z).length+70 := by
  have := filterAt_time L q d z.1
  have := filterAt_time L q d z.2
  unfold filterPair all; scalar_time; rw [List.length_append,Nat.mul_add]; omega

theorem retained_time (L q : ℕ) (l : EList) (z : Split) :
    retained.time ((L,q),l,z) ≤ (764*L+330)*l.length + (302*L+270)*(all z).length+200 := by
  have := filterPair_time L q (Trie.mask (2*L) (l.map (WM.address q))) z
  have := mark_time L q l
  unfold retained; scalar_time; omega

variable {a : Code ℝ f} {c : ℕ → ℕ} {L q : ℕ} {z : Split}
theorem trial_time (hc : Certified L a c) (h : Good L q (all z)) (t : Trial) :
    (trial a).time ((L,q),z,t) ≤ singleFee L (c L) := by
  obtain ⟨hr,ht,_⟩ := trial_spec hc h t
  let T := f (L,(q,q),BinaryNear.prices q t z)
  have hn : T.length ≤ 2^L := hr.sub.length_le.trans
    (show (pricedGraph h t).m ≤ 2^L by rw [← (synced h t).size]; exact h.length)
  have hm := retained_time L q T z
  have hh := prices_time q t z
  have h₁ := Nat.mul_le_mul_left (764*L+330) hn
  have h₂ := Nat.mul_le_mul_left (302*L+270) h.length
  have h₃ := h.length
  change a.time (L,(q,q),BinaryNear.prices q t z) ≤ _ at ht
  unfold singleFee trial; scalar_time
  dsimp only [T] at hm h₁
  ring_nf at hm h₁ h₂ ⊢
  omega

theorem batch_time (hc : Certified L a c) (h : Good L q (all z)) :
    (batch a).time ((L,q),z) ≤ batchFee L (c L) := by
  have := schedule_time L
  unfold batch batchFee
  apply le_trans (scan_inv _ _ _ _ (singleFee L (c L)+44)
    (fun _ y => Good L q (all y)) h ?_)
  · scalar_time; rw [tests_length]; simp only [Nat.add_mul]; omega
  · intro t _ _ _ y hy
    refine ⟨?_,(trial_spec hc hy t).2.2.1⟩
    have := trial_time hc hy t
    scalar_time; omega

end P
end
end WM.BinaryNear
