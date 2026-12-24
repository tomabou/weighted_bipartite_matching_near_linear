import WeightedMatching.Mirror.Layout
import WeightedMatching.Index

namespace WM.Mirror.P
open Machine Machine.Code
open Machine.Cmd (onInput each)

variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def left : Code W Direct.left := (nat 2).binary arg .mulI
def right : Code W Direct.right := left.binary (atom .oneI) .plusI

def keys : Code W (@Mirror.keys W) :=
  .scan (Γ := Edges W) (A := Edge W) (B := List ℕ) (l := fun l => l) (z := fun _ => [])
    (f := fun x => Direct.left (src x.2.2) :: Direct.right (dst x.2.2) :: x.2.1)
    arg (atom .nil)
    ((arg.snd.snd.snd.fst.seq left).binary
      ((arg.snd.snd.snd.snd.fst.seq right).binary arg.snd.fst .cons) .cons)

def erase : Cmd W (fun (x : List ℕ × ℕ) s => ((),Mirror.erase s x.2)) :=
  onInput (arg.snd.pair (atom .none)) Cmd.write

def step : Cmd W (fun (x : List ℕ × ℕ × ℕ) (s : Map) => insertKey (x.2.1,s) x.2.2) :=
  (onInput arg.snd.snd Cmd.read).bind <|
    .branch (arg.snd.unary .present) (.pure arg.fst.snd.fst)
      ((onInput (arg.fst.snd.snd.pair (arg.fst.snd.fst.unary .some)) Cmd.write).before
        (.pure (arg.fst.snd.fst.binary (atom .oneI) .plusI)))

def assign : Cmd W Mirror.assign :=
  (each arg erase).before (.scan arg (atom .zeroI) step)

def layout : Cmd W (fun E s => Mirror.layout (W := W) E s) := onInput (f := @Mirror.keys W) keys assign

def rank : Cmd W (fun (i : ℕ) (s : Map) => (Mirror.rank s i,s)) :=
  Cmd.read.seq (Cmd.pure (arg.binary (atom .zeroI) .getD))

macro "mirror_time" : tactic =>
  `(tactic| simp only [Cmd.time_changeFun,Cmd.time_onInput,Cmd.time_before,Cmd.time_seq,
    Cmd.time_bind,Cmd.time_read,Cmd.time_write,Cmd.time_left,Cmd.time_right,Cmd.time_pure,
    Cmd.time_branch,Cmd.time_caseOpt,effBind,effSeq,reading,arg,fst,snd,unary,binary,extend,
    time_seq,time_pair,time_atom,WM.Machine.Op.steps,time_branch,time_castFun,nat_time])

theorem keys_time (E : Edges W) : keys.time E ≤ 80*E.length+4 := by
  unfold keys right left
  apply le_trans (scan_le _ _ _ _ 74 ?_)
  · scalar_time; omega
  · intros; mirror_time; omega

theorem assign_time (k : List ℕ) (s : Map) :
    (assign (W := W)).time k s ≤ 128*k.length+21 := by
  unfold assign
  rw [Cmd.time_before]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add
    (Cmd.each_le _ _ _ _ 14 ?_) (Cmd.scan_le _ _ _ _ _ 78 ?_)) _)
  · mirror_time; omega
  · intros; unfold erase; mirror_time; omega
  · intros; unfold step; mirror_time; split <;> omega

theorem layout_time (E : Edges W) (s : Map) :
    layout.time E s ≤ 336*E.length+29 := by
  have h := assign_time (W := W) (Mirror.keys E) s
  have ht := keys_time E
  rw [keys_length] at h
  rw [layout,Cmd.time_onInput]
  omega

end WM.Mirror.P
