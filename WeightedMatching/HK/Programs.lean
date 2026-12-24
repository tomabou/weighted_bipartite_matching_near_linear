import WeightedMatching.HK.Cells

/-! Compiling each transition to cell operations. All the path and row
operations below observe only a head, a tail, or one specified cell. -/
namespace WM.HK.P
open Machine Machine.Code
open Machine.Cmd (onInput)

variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def todo : Code W (@HK.todo W) :=
  (arg.fst.binary arg.snd.fst .cons).pair arg.snd.snd

def skip : Cmd W (fun (a : Active W) s => HK.skip a s) :=
  (onInput arg.fst cut).before (Cmd.pure todo.inl)

abbrev Fwd (W : Type) := Config × Active W × Edge W
abbrev Take (W : Type) := Fwd W × Edge W

def push : Cmd W (fun (x : Take W) s =>
    HK.push x.1.1.1 x.1.2.1 x.1.2.2 x.2 s) :=
  (onInput arg.fst.snd.fst.fst cut).before <|
  (onInput arg.fst.snd.snd occupy).before <|
  (onInput (arg.fst.fst.fst.pair arg.snd.snd.fst) enter).before <|
  .pure (.inl ((arg.snd.snd.fst.binary arg.fst.snd.fst.snd.fst .cons).pair
    (arg.fst.snd.fst.snd.snd.fst.pair
      ((arg.fst.snd.snd.pair arg.snd).binary arg.fst.snd.fst.snd.snd.snd .cons))))

def success : Cmd W (fun (x : Fwd W) s => HK.success x.1 x.2.1 x.2.2 s) :=
  (onInput arg.snd.fst.fst cut).before <|
  (onInput arg.snd.snd occupy).before <|
  (onInput (arg.fst.pair arg.snd.fst.snd.fst) restart).before <|
  .pure (.inl (arg.snd.fst.snd.fst.pair (arg.snd.fst.snd.snd.fst.pair (atom .nil))))

def exploreFree : Cmd W (fun (x : Fwd W) s =>
    if decide (label s x.2.1.1 ≤ 0) then HK.skip x.2.1 s else HK.success x.1 x.2.1 x.2.2 s) :=
  (onInput arg.snd.fst.fst get).bind
    (.branch (arg.snd.fst.binary (atom .zeroI) .leI) (onInput arg.fst.snd.fst skip)
      (onInput arg.fst success))

def exploreTaken : Cmd W (fun (x : Take W) s =>
    if decide (label s x.1.2.1.1 ≤ label s (src x.2)) then HK.skip x.1.2.1 s
    else HK.push x.1.1.1 x.1.2.1 x.1.2.2 x.2 s) :=
  (onInput arg.fst.snd.fst.fst get).bind <|
  (onInput arg.fst.snd.snd.fst get).bind
    (.branch (arg.fst.snd.fst.binary arg.snd.fst .leI)
      (onInput arg.fst.fst.fst.snd.fst skip) (onInput arg.fst.fst push))

def explore : Cmd W (fun (x : Fwd W) s => HK.explore x.1 x.2.1 x.2.2 s) :=
  (onInput arg.snd.snd.snd.snd.fst mate).bind
    (.caseOpt arg.snd (onInput arg.fst exploreFree)
      (onInput (arg.fst.fst.pair arg.snd) exploreTaken))

abbrev Rev (W : Type) := Mode × Active W

def pop : Cmd W (fun (x : Rev W × Frame W) s => HK.pop x.1.1 x.1.2 x.2 s) :=
  (onInput (arg.fst.fst.pair arg.fst.snd.fst) retreat).before <|
  (onInput arg.snd.snd occupy).before <|
  .pure (.inl ((arg.snd.fst.snd.fst.binary arg.fst.snd.snd.fst .cons).pair
    (arg.fst.snd.snd.snd.fst.pair (arg.fst.snd.snd.snd.snd.unary .tail))))

def backEmpty : Cmd W (fun (x : Rev W) (s : RAM W) =>
    if x.1.1 then (Sum.inr (x.2.1::x.2.2.1),s) else (Sum.inl (HK.todo x.2),HK.raise s x.2.1)) :=
  .branch arg.fst.fst (.pure (.inr (arg.snd.fst.binary arg.snd.snd.fst .cons)))
    ((onInput arg.snd.fst raise).before (.pure (.inl (arg.snd.seq todo))))

def back : Cmd W (fun (x : Rev W) s => HK.back x.1 x.2 s) :=
  .caseOpt (arg.snd.snd.snd.snd.unary .head?) backEmpty pop

abbrev Visit (W : Type) := Config × Active W

def visit : Cmd W (fun (x : Visit W) s => HK.visit x.1 x.2 s) :=
  (onInput arg.snd.fst get).bind <|
    .branch ((arg.fst.fst.fst.fst.unary .negB).binary
      (arg.fst.fst.fst.snd.binary arg.snd.fst .leI) .andB)
      (.pure (.inl (arg.fst.snd.snd.fst.pair
        ((arg.fst.snd.fst.binary arg.fst.snd.snd.snd.fst .cons).pair (atom .nil)))))
      (.caseOpt (arg.snd.snd.fst.unary .head?)
        (onInput (arg.fst.fst.fst.pair arg.fst.snd) back)
        (onInput (arg.fst.fst.fst.pair (arg.fst.fst.snd.pair arg.snd)) explore))

def tick : Cmd W (fun (x : Config × Control W) s => HK.tick x.1 x.2 s) :=
  .caseOpt (arg.snd.fst.unary .head?) (.pure (.inr arg.snd.snd.fst))
    (onInput (arg.fst.fst.pair (arg.snd.pair ((arg.fst.snd.fst.unary .tail).pair
      arg.fst.snd.snd))) visit)

end WM.HK.P
