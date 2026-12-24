import WeightedMatching.Save.Programs
namespace WM.Save.P
open Machine Machine.Code
noncomputable section

theorem tag_time (n : ℕ) (s : Shelf) (v : ℕ) : tag.time (n,s,v) ≤ 151*n+70 := by
  have := Route.Refine.P.read_time n s.1 v; unfold tag; scalar_time; omega
theorem entry_time (n : ℕ) (s : Shelf) (v : ℕ) : entry.time (n,s,v) ≤ 151*n+80 := by
  have := Trie.P.get_time (W:=ℝ) n v s.2; unfold entry; scalar_time; omega
theorem owner_time (i v : ℕ) : owner.time (i,v) ≤ 24 := by
  rw [owner,time_castFun]; scalar_time; split <;> omega
theorem sum_time (n : ℕ) (g : Gains) (l : List ℕ) :
    sum.time ((n,g),l) ≤ 275*(n+1)*l.length+20 := by
  rw [sum,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (map_le _ _ _ (216*n+123) ?_) _) _)
  · have := sumW_time (l.map (fun a => Gain.price n g a))
    rw [List.length_map] at this; scalar_time; ring_nf at *; omega
  · intro i _
    have := Gain.P.price_time n g i; scalar_time; omega
theorem write_time (n : ℕ) (s : Shelf) (i u : ℕ) (l : List ℕ) (a : Book) :
    write.time (n,s,i,u,l,a) ≤ 350*(n+1)*(l.length+1) := by
  have := Route.Refine.P.assign_time n s.1 u l
  have := Trie.P.store_time n s.2 i a
  unfold write; scalar_time; ring_nf at *; omega
theorem clear_time (n : ℕ) (s : Shelf) (i : ℕ) (t : ℝ) :
    clear.time (n,s,i,t) ≤ 600*(n+1)*((Save.entry n s i).1.length+1) := by
  have := entry_time n s i
  have := write_time n s i 0 (Save.entry n s i).1 ([],0,t)
  unfold clear; scalar_time; ring_nf at *; omega
theorem push_time (n : ℕ) (g : Gains) (s : Shelf) (i : ℕ) (l : List ℕ) :
    push.time ((n,g),s,i,l) ≤ 1100*(n+1)*(l.length+1) := by
  let x : PushIn := ((n,g),s,i,l)
  let a := Save.entry n s i
  have hh := write_time n s i (i+1) l (l++a.1,Save.sum n g l+a.2.1,a.2.2)
  have ha := (arg (W:=ℝ) (Γ:=PushIn)).snd.snd.snd.append_le
    ((arg.fst.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq entry).fst x
  have he := entry_time n s i
  have hs := sum_time n g l
  simp only [push,x,a,arg,binary,fst,snd,time_atom,WM.Machine.Op.steps,time_pair,time_seq] at ha hh ⊢
  ring_nf at hh hs ⊢; omega

theorem touch_time (n : ℕ) (g : Gains) (a : Response) (e : Edit) :
    touch.time ((n,g),a,e) ≤ 151*n+125 := by
  have := entry_time n a.1 e.1
  unfold touch; scalar_time; cases e.2 <;> dsimp only [Sum.elim] <;> omega

theorem one_time (n : ℕ) (g : Gains) (a : Response) (e : Edit) :
    one.time ((n,g),a,e) ≤ 1600*(n+1)*((Save.touch n a.1 e).length+1) := by
  have ht := touch_time n g a e
  have hh := touch.append_le arg.snd.fst.snd ((n,g),a,e)
  simp only [one,arg,fst,snd,time_seq,time_pair,time_caseSum,time_atom,WM.Machine.Op.steps] at hh ⊢
  rcases e with ⟨i,t|l⟩
  · have := clear_time n a.1 i t
    simp only [Save.touch,Sum.elim] at *; ring_nf at *; omega
  · have := push_time n g a.1 i l
    simp only [Save.touch,Sum.elim] at *; ring_nf at *; omega
end
end WM.Save.P
