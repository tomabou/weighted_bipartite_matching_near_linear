import WeightedMatching.Mirror.Make
import WeightedMatching.Mirror.Correct

namespace WM.Mirror.P
open Machine Machine.Code
open Machine.Cmd (onInput each)
variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def originals : Cmd W (fun (E : Edges W) s => (false,Mirror.originals E s)) :=
  each (d := fun (x : Edges W × Edge W) s => ((),store s x.2))
    arg (onInput (arg.snd.fst.pair arg.snd) Cmd.write)

def selected : Code W (fun x : Edges W × Edge W => select 0 x.2) :=
  (arg.snd.fst.binary ((nat 4).binary (arg.snd.fst.binary (nat 4) .divI) .mulI) .minusI).binary
    (atom .zeroI) .eqI

def original : Cmd W (reading fun (x : Edges W × Edge W) s => Mirror.original s x.2) :=
  onInput (f := fun x : Edges W × Edge W => number x.2/4) (arg.snd.fst.binary (nat 4) .divI) Cmd.read

def project : Cmd W (fun (E : Edges W) s => (Mirror.project 0 s E,s)) :=
  Cmd.readMap (arg.filter selected) original

def decode : Cmd W (fun (o : Option (Edges W)) (s : Originals W) =>
    (o.elim [] (fun E => Mirror.project 0 s E),s)) :=
  (Cmd.caseOpt arg (.pure (atom .nil)) (onInput arg.snd project)).changeFun
    (by intro x s; cases x <;> rfl)

theorem originals_time (E : Edges W) (s : Originals W) : originals.time E s ≤ 50*E.length+5 := by
  unfold originals
  apply le_trans (Cmd.each_le _ _ _ _ 23 ?_)
  · mirror_time; omega
  · intros; mirror_time; omega

theorem project_time (E : Edges W) (s : Originals W) : project.time E s ≤ 220*E.length+19 := by
  unfold project
  apply le_trans (Cmd.readMap_le _ _ _ _ 35 ?_)
  · apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (filter_le _ _ _ 71 ?_) _) _)
    · have hh := List.length_filter_le (select 0) E
      change _ + (65+35)*(E.filter (select 0)).length+12 ≤ _
      mirror_time
      omega
    · intros; unfold selected; mirror_time; omega
  · intros; unfold original; mirror_time; omega

theorem decode_time {W : Type} [AddCommGroup W] [One W] [Mul W] [Div W] [LinearOrder W]
    {G : Instance W} {o : Option (Edges W)} (h : PerfectAnswer G o)
    (s : Originals W) : decode.time o s ≤ 220*G.m+35 := by
  unfold decode
  mirror_time
  cases o with
  | none => simp only [Option.elim]; omega
  | some X =>
    have hT := project_time X s
    have hl : X.length ≤ G.m := (h.2 X rfl).1.toMatching.length_le_edges
    simp only [Option.elim]
    omega

end WM.Mirror.P
