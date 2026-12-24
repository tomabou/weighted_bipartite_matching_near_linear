import WeightedMatching.Tally.Programs

namespace WM.Route.Tally.P
open Machine Machine.Code Trie Cut
noncomputable section

theorem list_time (n : ℕ) (a : Bag) :
    list.time (n,a) ≤ (533*n+480)*a.1+22 := by
  rw [list,snd,time_seq,time_atom]; simp only [WM.Machine.Op.steps]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (times_le _ _ _ _ (533*n+473) ?_) _) _)
  · scalar_time; ring_nf; omega
  · rintro ⟨a,l⟩
    have := step_time n a l
    scalar_time; omega

theorem keys_time {n : ℕ} {a : Bag} (h : Valid n a) :
    keys.time (n,a) ≤ 920*(n+1)*a.1+51 := by
  have ht := map_le list arg.snd.fst (n,a) 5 (by intros; scalar_time; omega)
  have hu := Trie.P.unique_time arg (c := 1) (by intro; exact le_rfl) n
    ((Tally.list n a).map (fun a => a.1))
  rw [List.length_map,h.enumerate.1] at hu
  rw [h.enumerate.1] at ht
  have := list_time n a
  unfold keys; simp only [arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps,time_pair] at *
  ring_nf at *; omega

theorem partition_time (n : ℕ) (a : Bag) (w : List ℕ) :
    partition.time (n,a,w) ≤ 920*(n+1)*w.length+20 := by
  apply le_trans (scan_le _ _ _ _ (915*n+614) ?_)
  · unfold zero; scalar_time; ring_nf; omega
  · rintro i _ ⟨a,b⟩
    have := move_time n a b i
    scalar_time; omega

theorem accumulate_time (n : ℕ) (a : Bag) (l : Source) :
    accumulate.time (n,a,l) ≤ 535*(n+1)*l.length+20 := by
  apply le_trans (backward_le _ _ _ _ (533*n+380) ?_)
  · scalar_time; ring_nf; omega
  · intro t _ b
    have := bump_time n b t.1 1
    scalar_time; omega

end
end WM.Route.Tally.P
