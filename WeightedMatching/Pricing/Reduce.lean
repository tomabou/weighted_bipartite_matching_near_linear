import WeightedMatching.Pricing.LowTime
namespace WM.Pricing
open Scale Expansion Trie Finset
open Route (Verts Source Token)
open Route.Transfer (Roll sheet Roster owner)
open Route.Cut (Mass volume freq)
noncomputable section

def row (n : ℕ) (r : Roll) (v : ℕ) :=
  bucket n (group n Prod.fst (sheet r)) v
def collapse (n : ℕ) (r : Roll) (p : T ℝ) (v : ℕ) :=
  middle n ((row n r v).map fun a => price n p a.2)
def reduce (n : ℕ) (r : Roll) (p : T ℝ) (w : List ℕ) :=
  tabulate n w (collapse n r p)
def weightError (V : Verts) (m : Mass) (t : ℝ) (p y : Vec ℕ) (a : ℝ) :=
  ∑ v ∈ V, (m v:ℝ)*rho t (p v-y v-a)

variable {n k : ℕ} {r : Roll} {V : Verts} {m : Mass} {w : List ℕ} {v : ℕ}
  {t : ℝ} {q : T ℝ}

structure CopyData (n k : ℕ) (r : Roll) (m : Mass) (w : List ℕ) : Prop where
  roster : Roster w.toFinset m n k r
  fit : Trie.Fits n w
  nodup : w.Nodup

namespace CopyData
variable (h : CopyData n k r m w)
include h

theorem bound : Bounded n Prod.fst (sheet r) :=
  fun _ hu => h.fit _ (List.mem_toFinset.mp (h.roster.sub _ hu))
theorem entry (hv : v ∈ w) : row n r v = segment Prod.fst (sheet r) v :=
  bucket_group h.bound (h.fit _ hv)
theorem length (hv : v ∈ w) : (row n r v).length = 2*m v := by
  rw [h.entry hv]; exact h.roster.times v (List.mem_toFinset.mpr hv)
theorem all : (w.flatMap (row n r)).Perm (sheet r) := by
  have hn : (w.map id).Nodup := by simpa using h.nodup
  rw [List.flatMap_congr (fun v hv => h.entry hv)]
  exact fibers Prod.fst hn (fun a ha => List.mem_map.mpr ⟨_,List.mem_toFinset.mp (h.roster.sub a ha),rfl⟩)
theorem size : (w.flatMap (row n r)).length = r.2.length :=
  h.all.length_eq.trans (List.length_map _)
theorem max : r.2.length ≤ 2^n := by
  rw [← h.roster.proper.card]
  exact (card_le_card (show r.2.toFinset ⊆ range (2^n) from fun _ hi =>
    mem_range.mpr (h.roster.proper.bounded _ hi))).trans (card_range _).le
theorem le (hv : v ∈ w) : (row n r v).length ≤ 2^n := by
  rw [h.entry hv]
  exact (List.length_filter_le _ _).trans (by rw [sheet,Route.Transfer.assign,List.length_map]; exact h.max)

theorem one (hv : v ∈ w) (p : T ℝ) (ht : 0 ≤ t) (y : Vec ℕ) (a : ℝ) :
    (m v:ℝ)*rho t (price n (reduce n r p w) v-y v-a) ≤
    ((row n r v).map fun e => rho t (price n p e.2-y e.1-a)).sum := by
  have hb := middle_bound (n := n) (l := (row n r v).map fun e => price n p e.2)
    (by rw [List.length_map]; exact h.le hv) ht (y v+a)
  rw [List.length_map,h.length hv,distance,List.map_map] at hb
  have he : ((row n r v).map fun e => rho t (price n p e.2-y e.1-a)) =
      (row n r v).map fun e => rho t (price n p e.2-(y v+a)) := by
    refine List.map_congr_left fun e he => ?_
    rw [h.entry hv] at he
    rw [show e.1 = v from of_decide_eq_true (List.mem_filter.mp he).2,sub_sub]
  rw [he,reduce,price_eq h.fit _ hv,collapse,sub_sub]
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at hb
  exact le_of_mul_le_mul_left hb (by norm_num : (0:ℝ)<2)

theorem total (p : T ℝ) (ht : 0 ≤ t) (y : Vec ℕ) (a : ℝ) :
    weightError w.toFinset m t (price n (reduce n r p w)) y a ≤
      deviation r.2.toFinset t (price n p) (y ∘ owner r.1) a := by
  let f := fun e : Token => rho t (price n p e.2-y e.1-a)
  have hh : deviation r.2.toFinset t (price n p) (y ∘ owner r.1) a = ((sheet r).map f).sum := by
    rw [deviation,List.sum_toFinset _ h.roster.proper.nodup,sheet,Route.Transfer.assign,List.map_map]; rfl
  rw [weightError,List.sum_toFinset _ h.nodup,hh,← (h.all.map f).sum_eq,sum_flatMap]
  exact List.sum_le_sum fun v hv => h.one hv p ht y a

end CopyData

theorem owns {a : Token} (ha : Route.Transfer.marked r a) : owner r.1 a.2 = a.1 := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha; rfl

end
end WM.Pricing
