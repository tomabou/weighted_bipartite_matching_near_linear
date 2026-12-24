import Near.Proof.Contracts
import WeightedMatching.Forest.Dispatch

/-!
# Rank interfaces for arbitrary forest height

An instance of Data for a runtime type can package its internal invariant.
We use this to abstract the tail of a recursive product, with a constant
number of rank levels independent of the compiler parameter.
-/
namespace WM.Bits.Interfaces

def freeze {A : Type} [dt : Data A] (g : Grade) : Data A where
  ok w _ x := @Data.ok A dt w g x
  grow h _ t := keep h t

local infixr:62 " ⋄ " => Grade.pair

def idx := Grade.leaf 4
def coeff := Grade.leaf 3
def value := Grade.leaf 7
def tag := value ⋄ value
def hit := idx ⋄ value
def action := value ⋄ idx ⋄ coeff
def link := idx ⋄ coeff ⋄ tag
def layer := link ⋄ hit

def ForestInv (h : ℕ) [Data (Wire.Bank ℝ h)] (b : Grade) : Prop :=
  Safe (Wire.P.blank (A := ℕ × ℕ) (W := ℝ) h) (idx ⋄ idx) b ∧
  Safe (Wire.P.atNode (W := ℝ) h) (idx ⋄ b ⋄ idx) tag ∧
  Safe (Wire.P.winner (W := ℝ) h) b hit ∧
  Safe (Wire.P.write (W := ℝ) h) (idx ⋄ b ⋄ idx ⋄ hit) b ∧
  Safe (Wire.P.go h) (idx ⋄ idx ⋄ b ⋄ idx ⋄ action ⋄ hit) b

def ForestZero : Prop :=
  letI : Data (Wire.Bank ℝ 0) := inferInstanceAs (Data (Wire.Queue ℝ))
  ForestInv 0 hit

def ForestSucc : Prop :=
  ∀ (h : ℕ) [Data (Wire.Bank ℝ h)], ForestInv h Grade.bot →
    letI : Data (Wire.Bank ℝ (h+1)) :=
      inferInstanceAs (Data (Wire.Layer ℝ × Wire.Bank ℝ h))
    ForestInv (h+1) (layer ⋄ Grade.bot)

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

run_meta do
  NearProof.generate ``ForestZero `WM.Bits.Interfaces.forestZero 0
  NearProof.generate ``ForestSucc `WM.Bits.Interfaces.forestSucc 1


theorem forest (h : ℕ) : ∃ d : Data (Wire.Bank ℝ h), @ForestInv h d Grade.bot := by
  induction h with
  | zero =>
    letI : Data (Wire.Bank ℝ 0) := inferInstanceAs (Data (Wire.Queue ℝ))
    exact ⟨freeze hit,forestZero⟩
  | succ h ih =>
    obtain ⟨d,hd⟩ := ih
    letI : Data (Wire.Bank ℝ (h+1)) :=
      inferInstanceAs (Data (Wire.Layer ℝ × Wire.Bank ℝ h))
    exact ⟨freeze (layer ⋄ Grade.bot),@forestSucc h d hd⟩

end WM.Bits.Interfaces
