import WeightedMatching.Direct.Parameters

/-! Number left and right vertices in a disjoint range and convert
the two descriptions of a price vector. -/
namespace WM.Direct
open Scale

def left (i : ℕ) := 2*i
def right (i : ℕ) := 2*i+1

abbrev Cell (W : Type) := Edge W × W × W

noncomputable section
def split (p : Vec ℕ) : Biprice := (fun i => p (left i),fun i => p (right i))

def merge (p : Biprice) : Vec ℕ :=
  fun i => if i%2=0 then p.1 (i/2) else p.2 (i/2)

theorem split_merge (p : Biprice) : split (merge p) = p := by
  apply Prod.ext <;> funext i <;> simp only [split,merge,left,right]
  · rw [if_pos (by omega),show 2*i/2=i by omega]
  · rw [if_neg (by omega),show (2*i+1)/2=i by omega]

end

variable {W : Type} [Field W] [LinearOrder W]

def delta (M : W) := 1 / (16*M^2)
def eta (M : W) := delta M / 64

namespace P
open Machine Machine.Code

def left : Code W Direct.left := (nat 2).binary arg .mulI
def right : Code W Direct.right := left.binary (atom .oneI) .plusI

def delta : Code W (fun x : W => Direct.delta x) :=
  ((atom .one).binary ((constant 16).binary (powW 2) .times) (.quotient div_zero)).castFun
    (by intro x; simp [Direct.delta])

def eta : Code W (fun x : W => Direct.eta x) :=
  (delta.binary (constant 64) (.quotient div_zero)).castFun (by intro x; simp [Direct.eta])

end P
end WM.Direct
