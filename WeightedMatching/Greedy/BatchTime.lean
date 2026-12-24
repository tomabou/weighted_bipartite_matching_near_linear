import WeightedMatching.Greedy.Relations
import WeightedMatching.Sequence

namespace WM.Route.Greedy.P
open Machine Machine.Code
noncomputable section

abbrev Job := Stage × Requests
abbrev Move := Parameters × Result × Request

def advance : Code ℝ (fun x : Move => Greedy.advance x.1 x.2.2 x.2.1) :=
  (((arg.fst.pair arg.snd.fst.fst).pair arg.snd.snd).seq offer).extend
    (((arg.snd.pair arg.fst.snd.fst.fst).seq update).pair
      (arg.snd.binary arg.fst.snd.fst.snd .cons))

def batch : Code ℝ (fun x : Job => Greedy.batch x.1 x.2) :=
  backward arg.snd (arg.fst.snd.pair (atom .nil)) ((arg.fst.fst.fst.pair arg.snd).seq advance)

def demand : Code ℝ Greedy.demand :=
  (arg.map arg.snd.fst.fst.len).seq sumI

def remaining : Code ℝ Greedy.remaining := arg.map arg.snd.fst

variable {n H z : ℕ} {l : List Edge} {V : Verts} {r : Requests} {a : Request}

theorem advance_time {u : Result} (g : Graph n V u.1) (ha : Legal V a)
    (hz : V.card ≤ z) (H : ℕ) :
    advance.time ((n,H,z),u,a) ≤ 66000*(n+1)*(H+1)*(z+u.1.length+1) := by
  have := offer_time g ha hz H
  have hu := update_time (Greedy.offer ((n,H,z),u.1) a) u.1
  rw [show bits (Greedy.offer ((n,H,z),u.1) a).2.1 = n by rfl] at hu
  unfold advance; scalar_time; ring_nf at *; omega

theorem batch_time (g : Graph n V l) (ha : Admissible V r) (hz : V.card ≤ z) (H : ℕ) :
    batch.time (((n,H,z),l),r) ≤ 67000*(n+1)*(H+1)*(z+l.length+1)*(r.length+1) := by
  unfold batch
  apply le_trans (backward_inv _ _ _ _ (66000*(n+1)*(H+1)*(z+l.length+1)+15)
    (fun _ t => t.1.Sublist l) (List.Sublist.refl _) ?_)
  · scalar_time; ring_nf; omega
  · intro a h _ _ u hs
    constructor
    · have ht := advance_time (u := u) (g.sub hs) (ha.legal a h) hz H
      have hm := Nat.mul_le_mul_left (66000*(n+1)*(H+1))
        (show z+u.1.length+1 ≤ z+l.length+1 by have := hs.length_le; omega)
      scalar_time; omega
    · exact List.Sublist.trans List.filter_sublist hs

theorem demand_time (r : Requests) :
    demand.time r ≤ 96*r.length+15*Greedy.demand r+15 := by
  rw [demand,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (map_pay _ _ _
    (fun a => 10+15*pending a) ?_) (sumI_time _)) _)
  · have he : (r.map (fun a => 10+15*pending a)).sum = 10*r.length+15*Greedy.demand r := by
      induction r with
      | nil => rfl
      | cons a r ih =>
        simp only [Greedy.demand,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
        ring_nf at *; omega
    scalar_time; rw [he,List.length_map]; omega
  · intro a _
    apply le_trans (len_le _ _)
    unfold pending; scalar_time; omega

theorem remaining_time (q : Reports) : remaining.time q ≤ 48*q.length+7 := by
  apply le_trans (map_le _ _ _ 5 (by intros; scalar_time; omega))
  scalar_time; omega

end
end WM.Route.Greedy.P
