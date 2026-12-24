import WeightedMatching.Cable.Build
namespace WM.Cable.P
open Machine Machine.Code
open Layer (Arc L R)
open Canopy (state Stack)
open Atlas (Chart addr)
noncomputable section

theorem present_time (n i : ℕ) (x : Stack) (v : ℕ) :
    present.time ((n,i),x,v) ≤ 300*(n+i+1) := by
  have := Canopy.P.state_time x i
  have := Track.P.cur_time n (state x i) v
  have := Atlas.P.addr_time n i (Track.cur n (state x i) v)
  unfold present; scalar_time; omega
theorem stored_time (n i : ℕ) (x : Stack) (v : ℕ) :
    stored.time ((n,i),x,v) ≤ 540*(n+i+1) := by
  have := Canopy.P.state_time x i
  have := Track.P.held_time n (state x i) v
  have := Atlas.P.addr_time n i (Track.held n (state x i) v)
  unfold stored; scalar_time; omega
theorem group_time (i j k u : ℕ) : group.time (i,j,k,u) ≤ 430 := by
  have := cur_time i; have := cur_time j; have := held_time k; have := held_time u
  have := two_time (Cable.cur i) (Cable.cur j); have := two_time (Cable.held k) (Cable.held u)
  unfold group; apply le_trans (append_le _ _ _)
  scalar_time; rw [length_pair]; omega
theorem slots_time (a : Params) (e : Arc) (i : ℕ) :
    slots.time ((a,e),i) ≤ 2350*(a.1.1+i+1) := by
  let n := a.1.1; let x := a.2.1
  have := present_time n i x (L e); have := present_time n i x (R e)
  have := stored_time n i x (L e); have := stored_time n i x (R e)
  have := group_time (Cable.present n i x (L e)) (Cable.present n i x (R e))
    (Cable.stored n i x (L e)) (Cable.stored n i x (R e))
  unfold slots; scalar_time; unfold n x L R src dst at *; omega
theorem body_time (a : Params) (e : Arc) :
    body.time (a,e) ≤ 2600*(a.1.1+a.1.2+1)*(a.1.2+1) := by
  unfold body
  apply le_trans (flatMap_le _ _ _ (2350*(a.1.1+a.1.2+1)) 4 ?_)
  · have := range_time (W:=ℝ) a.1.2
    scalar_time; rw [List.length_range]; ring_nf at *; omega
  · intro i hi
    have : i<a.1.2 := List.mem_range.mp hi; have := slots_time a e i
    exact ⟨by omega,by simp [Cable.slots,Cable.group]⟩
theorem build_time (a : Params) (e : Arc) :
    build.time (a,e) ≤ 3300*(a.1.1+a.1.2+1)*(a.1.2+1) := by
  have := Delta.P.residual_time a.1.1 a.2.2 e
  have := pin_time fixed (Delta.residual a.1.1 a.2.2 e)
  have := body_time a e
  unfold build; scalar_time; rw [nat_time]; unfold fixed at *; ring_nf at *; omega
end
end WM.Cable.P
