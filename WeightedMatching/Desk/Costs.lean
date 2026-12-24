import WeightedMatching.Desk.Time
namespace WM.Desk.P
open Machine Machine.Code Root
noncomputable section
variable {w b h : ℕ} {x : Mem h}

theorem adjust_time (hx : x.1.2.length=b^h) (w r L : ℕ) (M : ℝ) (e : Item) :
    (adjust h).time (w,r,L,M,x,e) ≤ Forest.fee w b h+151*w+2760*L+900 := by
  let i := Root.loc r e
  have := Root.P.loc_time r e
  have := fetch_time w x.2 i
  have := Forest.P.read_time hx w i
  have := Round.P.coefficient_time L ((Desk.fetch w x.2 i).2.1+Forest.read w x.1 i)
  unfold adjust; scalar_time; rw [powW_time]; unfold i at *; split <;> omega

theorem plans_time (hx : x.1.2.length=b^h) (w r L : ℕ) (M : ℝ) (l : ListE) :
    (plans h).time (w,r,L,M,x,l) ≤ (Forest.fee w b h+151*w+2760*L+1060)*l.length+20 := by
  unfold plans
  apply le_trans (map_le _ _ _ (Forest.fee w b h+151*w+2760*L+1000) ?_)
  · scalar_time; simp only [add_mul]; omega
  · intro e _; have := adjust_time hx w r L M e; scalar_time; omega

theorem refresh_time (hx : x.1.2.length=b^h) (w r L : ℕ) (M t : ℝ) (l : ListE) :
    (refresh h).time (t,w,r,L,M,x,l) ≤
      (2*Forest.fee w b h+400*w+2760*L+1520)*l.length+110 := by
  have := plans_time hx w r L M l
  have hh := store_time hx w r t (updates l (Desk.adjust w r L M x))
  rw [updates,List.length_map,← updates] at hh
  unfold refresh; scalar_time; ring_nf at *; omega

theorem color_time (w r : ℕ) (v : File) (e : Item) :
    color.time (w,r,v,e) ≤ 151*w+310 := by
  have := Root.P.loc_time r e
  have := fetch_time w v (Root.loc r e)
  have := Root.P.arc_time r e (Desk.fetch w v (Root.loc r e)).2.2
  unfold color; scalar_time; omega

theorem select_time (w r : ℕ) (v : File) (l : ListE) :
    select.time (w,r,v,l) ≤ (320*w+600)*l.length+25 := by
  have := solution_time w r v l
  unfold select
  apply le_trans (map_le _ _ _ (151*w+345) ?_)
  · have h : (Desk.solution w r v l).length ≤ l.length := List.length_filter_le ..
    have := Nat.mul_le_mul_left (43+(151*w+345)) h
    ring_nf at *; omega
  · intro e _; have := color_time w r v e; scalar_time; omega

theorem edits_time (w r : ℕ) (v v' : File) (l : ListE) :
    edits.time (w,r,v,v',l) ≤ (640*w+1200)*l.length+120 := by
  have := select_time w r v l
  have := select_time w r v' l
  unfold edits; scalar_time; ring_nf at *; omega

end
end WM.Desk.P
