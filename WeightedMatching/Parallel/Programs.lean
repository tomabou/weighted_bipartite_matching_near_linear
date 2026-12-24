import WeightedMatching.Parallel.Correct
import WeightedMatching.RAM.Read

namespace WM.Parallel.P
open Machine Machine.Code
open Machine.Cmd (onInput each)
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

abbrev At (W : Type) := Input W × Edge W

def addr : Code W (fun x : At W => address x.1.1.2 x.2) :=
  (arg.snd.snd.fst.binary arg.fst.fst.snd .mulI).binary arg.snd.snd.snd.fst .plusI

def seed : Cmd W (fun (x : At W) s => ((),Parallel.seed x.1.1.2 s x.2)) :=
  onInput (addr.pair arg.snd) Cmd.write

def improve : Cmd W (fun (x : At W) s => (false,Parallel.improve x.1.1.2 s x.2)) :=
  ((onInput addr Cmd.read).bind
    (.branch (arg.fst.snd.snd.snd.snd.binary arg.snd.snd.snd.snd .le)
      ((onInput arg.fst seed).seq (.pure (atom (.flag false))))
      (.pure (atom (.flag false))))).changeFun (by
        intro x s
        simp only [Parallel.improve,effBind,effSeq,wt]
        split <;> rfl)

def winners : Cmd W (fun (i : Input W) s => (false,Parallel.winners i.1.2 i.2 s)) :=
  (each arg.snd seed).before (each arg.snd.rev improve)

def keep : Cmd W (reading (fun (x : At W) s => Parallel.keep x.1.1.2 s x.2)) :=
  (onInput addr Cmd.read).bind (Cmd.pure (arg.snd.fst.binary arg.fst.snd.fst .eqI))

def subset : Cmd W (fun (i : Input W) s => (reduced i.1.2 i.2 s,s)) :=
  Cmd.readFilter arg.snd keep

def collapse : Cmd W (@Parallel.collapse W _) :=
  winners.before subset

theorem seed_time (x : At W) (s : Buckets W) : seed.time x s ≤ 50 := by
  unfold seed addr onInput
  ram_time
  omega

theorem improve_time (x : At W) (s : Buckets W) : improve.time x s ≤ 145 := by
  have := seed_time x s
  unfold improve addr onInput
  ram_time
  split <;> omega

theorem winners_time (i : Input W) (s : Buckets W) :
    winners.time i s ≤ 268*i.2.length+28 := by
  rw [winners,Cmd.time_before]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (Cmd.each_le _ _ _ _ 50 (fun _ _ _ => seed_time _ _))
    (Cmd.each_le _ _ _ _ 145 (fun _ _ _ => improve_time _ _))) _)
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_right (rev_le _ _) _) _) _) _)
  simp only [arg,snd,time_seq,time_atom,WM.Machine.Op.steps,List.length_reverse]
  omega

theorem subset_time (i : Input W) (s : Buckets W) :
    subset.time i s ≤ 135*i.2.length+15 := by
  unfold subset
  apply le_trans (Cmd.readFilter_le _ _ _ _ 60 ?_)
  · scalar_time; omega
  · intros; unfold keep addr onInput; ram_time; omega

theorem collapse_time (i : Input W) (s : Buckets W) :
    collapse.time i s ≤ 403*i.2.length+54 := by
  unfold collapse
  rw [Cmd.time_before]
  have h := winners_time i s
  have k := subset_time i (Parallel.winners i.1.2 i.2 s)
  dsimp only
  omega

end WM.Parallel.P
