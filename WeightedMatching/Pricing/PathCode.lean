import WeightedMatching.Pricing.Number
import WeightedMatching.Pricing.Small

namespace WM.Pricing.P
open Machine Machine.Code Trie
open Route (Path Dart Shipment Token)
noncomputable section

def links : Code ℝ Pricing.links := arg.map (arg.snd.snd.fst.pair arg.snd.snd.snd.fst)
def costs : Code ℝ (fun x : ℕ × Arcs => Pricing.costs x.1 x.2) :=
  (arg.fst.pair ((arg.snd.seq enum).map (arg.snd.fst.pair arg.snd.snd.snd.snd.snd))).seq Trie.P.table

abbrev Source := ℕ × T ℝ
def toll : Code ℝ (fun x : Source × Dart => Pricing.toll x.1.1 x.1.2 x.2) :=
  let p := (arg.fst.fst.pair (arg.fst.snd.pair arg.snd.fst.fst)).seq Trie.P.price
  branch arg.snd.snd p ((atom .zero).binary p .minus)
def along : Code ℝ (fun x : Source × Path => Pricing.along x.1.1 x.1.2 x.2) :=
  (arg.snd.map ((arg.fst.fst.pair arg.snd).seq toll)).seq sumW
variable {i : Token → ℕ}
def pathArc (f : Code ℝ i) : Code ℝ (fun x : Source × Shipment =>
    Pricing.pathArc i x.1.1 x.1.2 x.2) :=
  (atom .zeroI).pair ((arg.snd.fst.seq f).pair ((arg.snd.snd.fst.seq f).pair
    ((arg.fst.pair arg.snd.snd.snd).seq along)))
def routeList (f : Code ℝ i) : Code ℝ (fun x : Source × List Shipment =>
    Pricing.routeList i x.1.1 x.1.2 x.2) :=
  arg.snd.map ((arg.fst.fst.pair arg.snd).seq (pathArc f))

theorem links_time (l : Arcs) : links.time l ≤ 65*l.length+7 := by
  unfold links; apply le_trans (map_le _ _ _ 22 (by intros; scalar_time; decide)); scalar_time; omega

theorem costs_time (n : ℕ) (l : Arcs) : costs.time (n,l) ≤ 450*(n+1)*(l.length+1) := by
  have h := Trie.P.table_time (W := ℝ) n ((entries l).map fun a => (a.1,wt a.2))
  rw [List.length_map,show (entries l).length = l.length by simp [entries]] at h
  have he := enum_time (W := ℝ) l
  rw [costs,time_seq,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left h _) _)
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (map_le _ _ _ 21 (by intros; scalar_time; decide)) _) _) _) _)
  scalar_time
  rw [show ((List.range l.length).zip l).length = l.length by simp]
  ring_nf at *; omega

theorem toll_time (w : Source) (d : Dart) : toll.time (w,d) ≤ 200*(w.1+1) := by
  have := Trie.P.price_time w.1 w.2 d.1.1
  unfold toll; scalar_time; split <;> omega

theorem along_time (w : Source) (p : Path) :
    along.time (w,p) ≤ 300*(w.1+1)*p.length+18 := by
  have ht := sumW_time (p.map (Pricing.toll w.1 w.2))
  rw [List.length_map] at ht
  rw [along,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (map_le _ _ _ (200*(w.1+1)+15) ?_) _) _)
  · scalar_time; simp only [show (fun a => Pricing.toll w.1 w.2 a) = Pricing.toll w.1 w.2 from rfl]; ring_nf at *; omega
  · intro d _; have := toll_time w d; scalar_time; omega

theorem pathArc_time {f : Code ℝ i} (hf : ∀ a, f.time a ≤ 3) (w : Source) (s : Shipment) :
    (pathArc f).time (w,s) ≤ 80+300*(w.1+1)*(Route.steps s).length := by
  have := along_time w s.2.2
  have := hf s.1
  have := hf s.2.1
  unfold pathArc Route.steps; scalar_time; omega

theorem routeList_time {f : Code ℝ i} (hf : ∀ a, f.time a ≤ 3) (w : Source) (l : List Shipment) :
    (routeList f).time (w,l) ≤ 150*l.length+300*(w.1+1)*Route.mass l+9 := by
  unfold routeList
  apply le_trans (map_charge _ _ _ Route.steps 100 (300*(w.1+1)) ?_)
  · scalar_time; rw [List.length_flatMap]; unfold Route.mass; omega
  · intro s _; have := pathArc_time hf w s; scalar_time; omega

end
end WM.Pricing.P
