import WeightedMatching.Game.Slice

namespace WM.Route.Game.P
open Machine Machine.Code
open Greedy (Pair Requests)
noncomputable section
variable {u : Task} {t : Slice} {m i : ℕ} {a : Arena} {l : List Pair}
  {z : List ℕ} {r : Requests}

theorem slice_time (ht : exchange.time (a,l) ≤ fee a l.length + 30)
    (hh : Fair (verts a) l)
    (he : (Game.exchange a l).elim (Filled a l) (Separated a)) (z : List ℕ) :
    slice.time ((a,z),l) ≤ fee a l.length+230*l.length+115*(Greedy.items l).length+100 := by
  have hs := separate_time l
  have ha := fun r : Requests =>
    append_le (W := ℝ) (arg.snd.seq leftover) arg.fst.fst.snd (((a,z),l),r)
  unfold slice; scalar_time
  cases hg : Game.exchange a l with
  | inr => simp only [Sum.elim]; omega
  | inl r =>
    rw [hg] at he
    change Filled a l r at he
    have hl : (Greedy.all r).length ≤ (Greedy.items l).length := by
      rw [← List.toFinset_card_of_nodup hh.nodup,← List.toFinset_card_of_nodup he.served.1.disjoint]
      exact Finset.card_le_card fun _ hv =>
        List.mem_toFinset.mpr (he.remaining.2 (List.mem_toFinset.mp hv))
    have := he.served.2.1.length_eq
    have := leftover_time r
    specialize ha r
    simp only [arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps] at ha
    simp only [Sum.elim]; omega

theorem bisect_spec (hu : Suitable u m) (hi : i < u.2.1) (o : Slicing)
    (h : Running u m i o) :
    Running u m (i+1) (Game.bisect u.1 o) ∧ bisect.time (u.1,o) ≤ sliceRate u := by
  cases o with
  | inr =>
    refine ⟨h,?_⟩
    have := Nat.zero_le (2^u.2.1); unfold bisect sliceRate; scalar_time; simp only [Sum.elim]; omega
  | inl t =>
    change Sliced u m i t at h
    have hf := fair_divide (h.equal hi) (h.grouped hu)
    obtain ⟨he,ht⟩ := exchange_spec hu.ok hf
    have hh := slice_time ht hf he t.2
    have hl : (Game.divide t.1).length = 2^i := by rw [Game.divide,List.length_map,h.len]
    rw [hl,divide_items,h.flat] at hh
    have hd := divide_time t.1
    rw [h.flat,h.len] at hd
    have hm := Nat.pow_le_pow_right (show 0 < 2 by decide) hi.le
    have := fee_mono u.1 hm
    constructor
    · simp only [Game.bisect,Sum.elim,Game.slice]
      cases hj : Game.exchange u.1 (Game.divide t.1) with
      | inl r => rw [hj] at he; exact h.step hu hi he
      | inr v => rw [hj] at he; exact he
    · unfold bisect sliceRate; scalar_time; simp only [Sum.elim]; omega

theorem partition_spec (h : Suitable u m) :
    Running u m u.2.1 (Game.partition u) ∧ partition.time u ≤ sliceCost u := by
  have hs := times_spec (W := ℝ) (Γ := Task) arg.snd.fst
    (((arg.snd.snd.binary (atom .nil) .cons).pair (atom .nil)).inl)
    ((arg.fst.fst.pair arg.snd).seq bisect) u (Running u m)
    (sliceRate u+12) h.init (by
      intro i hi o ho
      obtain ⟨he,ht⟩ := bisect_spec h hi o ho
      exact ⟨he,by scalar_time; omega⟩)
  refine ⟨hs.1,hs.2.trans ?_⟩
  scalar_time; unfold sliceCost; ring_nf; omega

end
end WM.Route.Game.P
