import WeightedMatching.Route.Cells

namespace WM.Route.P
open Machine Machine.Code Trie
noncomputable section
variable {A : Type}

theorem head_time (d : Dart) : head.time d ≤ 12 := by
  unfold head; scalar_time; split <;> omega

theorem read_time (x : Settings) (t : T A) (i : ℕ) :
    read.time (x,t,i) ≤ 151*bits x+54 := by
  have := Trie.P.get_time (W := ℝ) (bits x) i t
  unfold read; scalar_time; unfold bits at *; omega

theorem write_time (x : Settings) (t : T A) (i : ℕ) (a : A) :
    write.time (x,t,i,a) ≤ 231*bits x+100 := by
  have := Trie.P.write_time (W := ℝ) (bits x) i t (some a)
  unfold write; scalar_time; unfold bits at *; omega

theorem live_time (x : Settings) (d : Dart) :
    live.time (x,d) ≤ 151*bits x+135 := by
  have := read_time x x.2.2 d.1.1
  unfold live same; scalar_time
  cases get (bits x) x.2.2 d.1.1 <;> simp only [Option.elim_none,Option.elim_some] <;> omega

theorem row_time (x : Settings) (i : ℕ) :
    row.time (x,i) ≤ 151*bits x+76 := by
  have := read_time x x.2.1 i
  unfold row; scalar_time; omega

theorem cell_time (x : Settings) (r : Rows) (i : ℕ) :
    cell.time (x,r,i) ≤ 302*bits x+147 := by
  have := read_time x r i
  have := row_time x i
  unfold cell; scalar_time; omega

theorem ht_time (x : Settings) (r : Rows) (i : ℕ) :
    ht.time (x,r,i) ≤ 302*bits x+149 := by
  have := cell_time x r i; unfold ht; scalar_time; omega

theorem slots_time (x : Settings) (s : Slots) (i : ℕ) :
    slots.time (x,s,i) ≤ 151*bits x+58 := by
  have := read_time x s i
  unfold slots; scalar_time; omega

theorem units_time (x : Settings) (f : Flow) (d : Dart) :
    units.time (x,f,d) ≤ 151*bits x+90 := by
  have := read_time x f d.1.1
  unfold units; scalar_time; omega

theorem avail_time (x : Settings) (f : Flow) (d : Dart) :
    avail.time (x,f,d) ≤ 151*bits x+163 := by
  have := units_time x f d
  unfold avail openD; scalar_time; split_ifs <;> omega

theorem alter_time (x : Settings) (f : Flow) (d : Dart) :
    alter.time (x,f,d) ≤ 382*bits x+251 := by
  have := units_time x f d
  have := write_time x f d.1.1
    (if d.2 then Route.units x f d.1+1 else Route.units x f d.1-1)
  unfold alter; scalar_time; split_ifs at * <;> omega

theorem pour_time (x : Settings) (f : Flow) (p : Path) :
    pour.time (x,f,p) ≤ (382*bits x+267)*p.length+12 := by
  unfold pour
  apply le_trans (scan_le _ _ _ _ (382*bits x+261) ?_)
  · scalar_time; rw [show 6+(382*bits x+261) = 382*bits x+267 by omega]; omega
  · intro d _ a
    have := alter_time x a d
    scalar_time; omega

theorem skip_time (x : Settings) (r : Rows) (i : ℕ) :
    skip.time (x,r,i) ≤ 533*bits x+296 := by
  have := cell_time x r i
  have := write_time x r i (Route.ht x r i,(Route.left x r i).tail)
  unfold skip; scalar_time
  unfold Route.ht Route.left at *
  omega

theorem raise_time (x : Settings) (r : Rows) (i : ℕ) :
    raise.time (x,r,i) ≤ 684*bits x+367 := by
  have := ht_time x r i
  have := row_time x i
  have := write_time x r i (Route.ht x r i+1,Route.row x i)
  unfold raise; scalar_time; omega

theorem active_time (v : ℕ) (p : Path) : active.time (v,p) ≤ 25 := by
  unfold active; scalar_time
  cases p.head? with
  | none => exact by decide
  | some a =>
    have := head_time a
    simp only [Option.elim_some]; omega

end
end WM.Route.P
