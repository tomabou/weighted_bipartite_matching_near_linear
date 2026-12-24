import Near.Grades
import WeightedMatching.Chain.Programs

/-!
# A stable interface for one dynamic stage
-/
namespace WM.Bits.Interfaces
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 0
local infixr:62 " ⋄ " => Grade.pair

def width := Grade.leaf 1
def volume := Grade.leaf 6
def mass := Grade.leaf 3
def gain := Grade.leaf 3
def depth := Grade.leaf 1
def request := (width ⋄ width) ⋄ volume ⋄ depth
def cal := ((width ⋄ width) ⋄ volume ⋄ idx) ⋄ depth
def arc := (idx ⋄ idx ⋄ idx ⋄ mass) ⋄ mass
def log := depth ⋄ idx ⋄ idx ⋄ mass
def outRank := Grade.leaf 4
def wave := depth ⋄ idx ⋄ outRank
def ask := (outRank ⋄ outRank ⋄ outRank ⋄ depth ⋄ idx ⋄ outRank ⋄ outRank) ⋄ wave ⋄ wave

def StageInv (D J r : ℕ) [Data (Chain.Params r)] [Data (Chain.State r)]
    (a s : Grade) : Prop :=
  Safe (Chain.P.params D J r) request a ∧
  Safe (Chain.impl D r).start.code (a ⋄ log ⋄ gain ⋄ arc) (s ⋄ log) ∧
  Safe (Chain.impl D r).wipe.code (s ⋄ log) log ∧
  Safe (Chain.impl D r).remove.code ((s ⋄ log) ⋄ arc) (s ⋄ log) ∧
  Safe (Chain.impl D r).add.code ((s ⋄ log) ⋄ arc) (s ⋄ log) ∧
  Safe (Chain.impl D r).raise.code ((s ⋄ log) ⋄ idx ⋄ gain) (s ⋄ log) ∧
  Safe (Chain.impl D r).ask.code s ask

def zeroParam := width ⋄ depth
def zeroState := zeroParam ⋄ gain ⋄ arc

def StageZero : Prop := ∀ (D J : ℕ),
  letI : Data (Chain.Params 0) := inferInstanceAs (Data Stage.Bottom.Param)
  letI : Data (Chain.State 0) := inferInstanceAs (Data Stage.Bottom.State)
  StageInv D J 0 zeroParam zeroState

def succParam := cal ⋄ Grade.bot

/-- The shape follows Roll.State. A list or trie carries the grade of
its entries, so there is no dependence on the current number of entries.
The two recursive tails at Params and Core are abstract: their invariants
have already been packaged by freeze. -/
def succState : Grade :=
  let r0 := Grade.bot
  let r1 := Grade.leaf 1
  let r2 := Grade.leaf 2
  let r3 := Grade.leaf 3
  let r4 := Grade.leaf 4
  let bag := r2 ⋄ idx ⋄ r2
  let rule := ((r1 ⋄ r1) ⋄ r1 ⋄ r3) ⋄ (r2 ⋄ r2 ⋄ idx) ⋄ r3 ⋄ r1
  let adjacency := ((idx ⋄ idx ⋄ idx) ⋄ r0) ⋄ idx ⋄ idx ⋄ idx
  let mesh := rule ⋄ ((r1 ⋄ r2 ⋄ idx ⋄ r0) ⋄ adjacency) ⋄ idx ⋄ r2
  let journal := r0 ⋄ r0 ⋄ (idx ⋄ idx) ⋄ idx ⋄ idx
  let packet := ((mesh ⋄ bag) ⋄ journal ⋄ bag) ⋄ bag
  let board := r0 ⋄ idx ⋄ packet
  let owners := idx ⋄ bag
  let params := (rule ⋄ r1) ⋄ r1 ⋄ r1 ⋄ r2
  let index := (arc ⋄ arc) ⋄ r0
  let ruler := params ⋄ index ⋄ owners ⋄ board
  let partition := owners ⋄ r0 ⋄ mass ⋄ mass
  let shelf := idx ⋄ idx ⋄ mass ⋄ mass
  let track := (partition ⋄ shelf) ⋄ (idx ⋄ idx) ⋄ idx ⋄ idx
  let device := (ruler ⋄ r0) ⋄ gain ⋄ track
  let queue := idx ⋄ gain ⋄ mass
  let fixed := ((width ⋄ width) ⋄ mass ⋄ mass) ⋄ idx
  let registry := idx ⋄ arc ⋄ r0
  let table := (fixed ⋄ registry) ⋄ (device ⋄ queue) ⋄ r0
  (succParam ⋄ r4 ⋄ r0) ⋄ table

def StageSucc : Prop :=
  ∀ (D J r : ℕ) [Data (Chain.Params r)] [Data (Chain.State r)],
    StageInv D J r Grade.bot Grade.bot →
    letI : Data (Chain.Params (r+1)) := inferInstanceAs (Data (Epoch.Params (Chain.Params r)))
    letI : Data (Chain.State (r+1)) :=
      inferInstanceAs (Data (Roll.State (Chain.Params r) (Chain.State r)))
    StageInv D J (r+1) succParam succState

set_option maxRecDepth 40000
set_option Elab.async false

run_meta do
  NearProof.generate ``StageZero `WM.Bits.Interfaces.stageZero 0
  NearProof.generate ``StageSucc `WM.Bits.Interfaces.stageSucc 1

theorem stage (D J r : ℕ) :
    ∃ (dp : Data (Chain.Params r)) (ds : Data (Chain.State r)),
      @StageInv D J r dp ds Grade.bot Grade.bot := by
  induction r with
  | zero =>
    letI : Data (Chain.Params 0) := inferInstanceAs (Data Stage.Bottom.Param)
    letI : Data (Chain.State 0) := inferInstanceAs (Data Stage.Bottom.State)
    exact ⟨freeze zeroParam,freeze zeroState,stageZero D J⟩
  | succ r ih =>
    obtain ⟨dp,ds,h⟩ := ih
    letI : Data (Chain.Params (r+1)) := inferInstanceAs (Data (Epoch.Params (Chain.Params r)))
    letI : Data (Chain.State (r+1)) :=
      inferInstanceAs (Data (Roll.State (Chain.Params r) (Chain.State r)))
    exact ⟨freeze succParam,freeze succState,@stageSucc D J r dp ds h⟩

end WM.Bits.Interfaces
