import WeightedMatching.Layer.Offer

namespace WM.Layer
open Route.Refine Route.Cut Finset
open Route.Repair (ratio)
noncomputable section

variable {G : Model} {H U : SetE} {r q s t : Owners} {b : Notice} {e : Arc}
  {N C c k d f d' f' w : ℕ} {x : State} {y : Step}

theorem move_lock (hs : H ⊆ G.E) (h : Budget G N) (hc : Change G.X G.a.n r b q)
    (ht : mass (active H q) G.copies=mass (active H r) G.copies+c) (s : Owners) :
    lock G H q (s ∘ r)+(payMove G H r s q (moved b)+1) ≤ lock G H r (s ∘ r) + 6*(limit G*c) := by
  have h1 := Nat.mul_le_mul_left (8*G.a.θ) (hc.spend G.weight)
  have h2 := activation h.space hc hs ht
  have h3 := Nat.mul_le_mul_left (8*G.a.θ) (energy_spend hc ((active_sub H (s ∘ r)).trans hs))
  have hv : 0 < volume G.weight (moved b) :=
    volume_pos (fun v _ => G.positive v) hc.subX hc.nonempty
  have hp := Nat.mul_pos G.a.ok.factor hv
  unfold payMove lock
  ring_nf at h1 h3 ⊢; omega

theorem moving (a : Account G N H r s d f w x) (h : Budget G N)
    (hc : Change G.X G.a.n r b q) (hi : small G N H q d) :
    Offer G N H q (s ∘ r) d f (used G H (s ∘ r) f) w (payMove G H r s q (moved b)) := by
  obtain ⟨c,he⟩ := Nat.exists_eq_add_of_le (mass_mono G.copies (active_next hc a.sub))
  have hh := move_lock a.sub h hc he s
  have hw := a.saved
  refine ⟨a.sub,hi,rfl,?_⟩
  have hu : used G H q d=used G H r d+c := by rw [used,used,he,add_right_comm]
  rw [hu]
  unfold allot at hw ⊢; unfold limit at hh
  ring_nf at hh hw ⊢; omega

theorem split_step (a : Account G N H r s d f w x) (h : Budget G N)
    (hc : Change G.X G.a.n r b q) (hi : small G N H q d)
    {I : Index} (ht : Current G.toBase G.a.n H I) :
    let u := ((G.env I,x),b)
    let k := payMove G H r s q (moved b)+1
    let y := splitOne G.a.g G.a.d u
    (∃ t, Account G N H q t d f (w+k) y.1 ∧ Trace G.X G.a.n (s ∘ r) y.2 (t ∘ q)) ∧
    (P.splitOne G.a.g G.a.d).time u+G.funds y.1 ≤ G.funds x+G.cost*k := by
  have ho := moving a h hc hi
  obtain ⟨hy,ht⟩ := split_one a.rep ht hc (a.offer_space h ho)
  exact ⟨finish a h ho hy,ht⟩

theorem remove_step (a : Account G N H r s d f w x) (h : Budget G N)
    (he : e ∈ H) (I : Index) :
    let u := ((G.env I,x),e)
    let k := lost G.copies r e+2
    let y := removeOne G.a.g G.a.d u
    (∃ t, Account G N (H.erase e) r t (d+lost G.copies r e)
      (f+lost G.copies (s ∘ r) e) (w+k) y.1 ∧ Trace G.X G.a.n (s ∘ r) y.2 (t ∘ r)) ∧
    (P.removeOne G.a.g G.a.d).time u+G.funds y.1 ≤ G.funds x+G.cost*k := by
  have ho := deletion a he
  obtain ⟨hy,ht⟩ := remove_one a.rep a.sub he (a.offer_space h ho) I
  exact ⟨finish a h ho hy,ht⟩

end
end WM.Layer
