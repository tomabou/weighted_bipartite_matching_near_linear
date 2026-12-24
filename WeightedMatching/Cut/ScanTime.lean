import WeightedMatching.Cut.ScanCode

namespace WM.Route.Cut.Scan
open Machine Machine.Code Trie
noncomputable section

def scale (p : Pack) := (bits p.1.1+1)*(p.2.1.length+p.2.2.length+1)
namespace P

theorem good_time (q : Probe) : good.time q ≤ 700*scale q.1.1.1 := by
  have := count_time q
  have := weight_time q
  unfold good scale; scalar_time; ring_nf at *; omega

theorem first_time (q : Query) : first.time q ≤ 800*scale q.1.1*(q.1.2.2+1) := by
  rw [first,binary,time_seq,time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (pick_le _ _ _ (700*scale q.1.1) (fun i _ => good_time (q,i))) _) _) _) _)
  have := range_time (W := ℝ) q.1.2.2
  scalar_time; rw [List.length_range]; unfold scale; ring_nf at *; omega

theorem run_time (q : Query) : run.time q ≤ 1200*scale q.1.1*(q.1.2.2+1) := by
  have := first_time q
  have hv := vertices_time (q,Scan.first q)
  unfold run; scalar_time; dsimp only at hv
  unfold scale at *; ring_nf at *; omega

theorem direction_time (p : Input) : direction.time p ≤ 700*scale p.1 := by
  have := size_time p.1.1 p.1.2.1
  have hw := weight_time ((p,true),p.2.2)
  unfold direction; scalar_time; dsimp only at hw
  unfold scale; ring_nf at *; omega

theorem both_time (p : Input) : both.time p ≤ 2000*scale p.1*(p.2.2+1) := by
  have := direction_time p
  have hr := run_time (p,Scan.direction p)
  unfold both; scalar_time; dsimp only at hr
  unfold scale at *; ring_nf at *; omega

end P

structure Complete (V : Verts) (E : Edges) (m : Mass) (p : Pack) : Prop extends Cover V E m p where
  full : p.2.1.toFinset = V
  graph : p.2.2.toFinset = E

variable {x : Settings} {V : Verts} {E : Edges} {m : Mass} {s : State}
  {w : T ℕ} {l : List ℕ} {e : List Edge} {b R : ℕ}

def pack (x : Settings) (s : State) (w : T ℕ) (l : List ℕ) (e : List Edge) : Pack :=
  ((x,rows s,w),l,e)

theorem Complete.covers
    (h : Complete V E m (pack x s w l e)) (o : Bool) (b R : ℕ) :
    Covers V E m (if o then high x s else low x s) ((pack x s w l e,b,R), o) := by
  refine ⟨h.toCover,?_,?_,?_⟩
  · intro v _; cases o <;> rfl
  · dsimp only
    rw [h.full]; exact layer_sub _ _ _
  · intro a ha _
    dsimp only; rw [h.graph]; exact ha

theorem Complete.chosen (h : Complete V E m (pack x s w l e)) (b R : ℕ) :
    Covers V E m (choose V m R (high x s) (low x s))
      ((pack x s w l e,b,R), direction (pack x s w l e,b,R)) := by
  have hf := h.covers true b R
  have hx : weight (((pack x s w l e,b,R),true),R) = volume m (layer V (high x s) R) :=
    hf.weight_eq (j := R) le_rfl
  have hy := size_eq h.vertices h.vsub h.measure
  rw [h.full] at hy
  unfold direction
  dsimp only
  rw [hx,hy]
  unfold choose
  simp only [two_mul]
  split
  · next hh => rw [decide_eq_true hh]; exact h.covers true b R
  · next hh => rw [decide_eq_false hh]; exact h.covers false b R

theorem search_both (h : Complete V E m (pack x s w l e))
    (hc : Candidate V E m b R (choose V m R (high x s) (low x s)))
    (h0 : 0 < volume m (layer V (choose V m R (high x s) (low x s)) 0)) :
    let r := P.both.run (pack x s w l e,b,R)
    Found V E m b r.val ∧ layer V (choose V m R (high x s) (low x s)) 0 ⊆ r.val.toFinset ∧
    r.time ≤ 2000*(bits x+1)*(l.length+e.length+1)*(R+1) := by
  have hh := (h.chosen b R).found hc h0
  dsimp only; rw [Code.value]
  refine ⟨hh.1,hh.2,(P.both_time _).trans ?_⟩
  simp [scale,pack,mul_assoc]

end
end WM.Route.Cut.Scan
