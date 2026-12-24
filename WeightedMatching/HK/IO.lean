import WeightedMatching.HK.Output

namespace WM.HK.P
open Machine Machine.Code
open Machine.Cmd (onInput each)

variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def clear : Cmd W (fun i (s : RAM W) => ((),HK.clear s i)) :=
  (onInput (arg.pair ((atom .zeroI).pair ((atom .nil).pair (atom .nil)))) set).before
    (onInput (arg.pair (atom .none)) Cmd.write.right)

def wipe : Cmd W (fun vs (s : RAM W) => (false,HK.wipe vs s)) :=
  each arg (onInput arg.snd clear)

def install : Cmd W (fun e (s : RAM W) => ((),HK.install s e)) :=
  (onInput arg.snd.fst get).bind <|
    onInput ((arg.fst.binary arg.snd.snd.snd .cons).extend
      (arg.fst.fst.snd.fst.pair ((atom .zeroI).pair (arg.snd.pair arg.snd)))) set

def setup : Cmd W (fun (x : List ℕ × Edges W) s => (false,HK.setup x.1 x.2 s)) :=
  (onInput arg.fst wipe).before (each arg.snd (onInput arg.snd install))

def picked : Cmd W (fun (e : Edge W) (s : RAM W) => (HK.picked s e,s)) :=
  (onInput arg.snd.snd.fst mate).bind
    (.pure (.caseOpt arg.snd (atom (.flag false)) (arg.snd.fst.binary arg.fst.fst.fst .eqI)))

def choose : Cmd W (fun (x : Edges W × Edges W × Edge W) s =>
    ((if HK.picked s x.2.2 then x.2.2::x.2.1 else x.2.1),s)) :=
  (onInput arg.snd.snd picked).bind <|
    .pure (.branch arg.snd (arg.fst.snd.snd.binary arg.fst.snd.fst .cons) arg.fst.snd.fst)

def collect : Cmd W (fun (E : Edges W) s => (HK.collect E s,s)) :=
  (Cmd.scan arg (atom .nil) choose).changeFun (by
    intro E s
    unfold effScan HK.collect
    suffices ∀ (l a : Edges W),
        (l.foldl (fun t e => ((if HK.picked t.2 e then e::t.1 else t.1),t.2)) (a,s)) =
        (l.foldl (fun acc e => if HK.picked s e then e::acc else acc) a,s) from this E []
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons e l ih => exact fun _ => ih _)

theorem wipe_time (vs : List ℕ) (s : RAM W) : wipe.time vs s ≤ 85*vs.length+5 := by
  unfold wipe
  apply le_trans (Cmd.each_le _ _ _ _ 58 ?_)
  · cell_time; omega
  · intros; unfold clear set; cell_time; omega

theorem setup_time (vs : List ℕ) (E : Edges W) (s : RAM W) :
    setup.time (vs,E) s ≤ 85*vs.length+115*E.length+30 := by
  have h := wipe_time vs s
  rw [setup,Cmd.time_before]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Cmd.each_le _ _ _ _ 88 ?_) _) _)
  · cell_time; omega
  · intros; unfold install set get; cell_time; omega

theorem picked_time (e : Edge W) (s : RAM W) : picked.time e s ≤ 52 := by
  unfold picked mate
  cell_time
  cases s.2 e.2.2.1 <;> simp only [Option.elim] <;> omega

theorem collect_time (E : Edges W) (s : RAM W) :
    collect.time E s ≤ 110*E.length+5 := by
  rw [collect,Cmd.time_changeFun]
  apply le_trans (Cmd.scan_le _ _ _ _ _ 101 ?_)
  · cell_time; omega
  · intro e _ b t
    have := picked_time e t
    unfold choose
    cell_time
    split <;> omega

end WM.HK.P
