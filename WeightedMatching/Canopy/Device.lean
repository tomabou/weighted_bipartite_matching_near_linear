import WeightedMatching.Canopy.Edit
namespace WM.Canopy
open Route.Refine Finset Machine Machine.Code
open Layer (Base SetE Arc)
open Track (Scene Place)
open Tower (Profile Messages Changes level)
open Partition (Config)
noncomputable section

def height (D : ℕ) := Ruler.depth D+1
abbrev Device := (Ruler.State × Partition.Mask) × Save.Gains × Stack
def info (n : ℕ) (x : Device) := Partition.config n x.1.1.2.1 x.1.2 x.2.1
def assembleCost (D n k : ℕ) := Ruler.editCost D (n,k)+expense n (height D)+1000*(n+D+1)
def launchCost (D n k N : ℕ) :=
  Ruler.initial D (n,k) N+startCost n (height D) N+height D*Track.deposit n N+1000*(n+D+N+1)
def capacity (D n k : ℕ) := budgetAt k n (height D)
def charge (B : Base) (D n : ℕ) (p : Ladder) (v : ℕ) := v+score B n (height D) p
def reserveMarks (B : Base) (D n k : ℕ) (a : Scene) (p : Ladder) :=
  credit B k n (height D) a p

structure Valid (B : Base) (D n k N : ℕ) (a : Scene) (p : Ladder) (x : Device) (v : ℕ) : Prop where
  tree : ∃ rs, Ruler.Valid D n k N B a.H x.1.1 rs v ∧ profile (height D) p=id::rs
  levels : Levels B k n (height D) a p x.2.2
  marks : Partition.Knows B.X n a.Z x.1.2
  gains : x.2.1=a.g

structure Changed (B : Base) (D n k N : ℕ) (a : Scene) (p : Ladder) (v : ℕ) (d : Scene)
    (q : Ladder) (w : ℕ) (t : ℕ) (y : Device) (time : ℕ) : Prop where
  valid : Valid B D n k N d q y w
  frame : Frame B n (height D) a p d q y.2.2
  localCost : time+250*size B (height D) y.2.2+charge B D n q w ≤ charge B D n p v+assembleCost D n k
  childCost : small (height D) y.2.2+reserveMarks B D n k d q ≤
    reserveMarks B D n k a p+capacity D n k*t

structure Opened (B : Base) (D n k N : ℕ) (a : Scene) (vs : List ℕ)
    (q : Ladder) (w : ℕ) (y : Device) (time : ℕ) : Prop where
  valid : Valid B D n k N a q y w
  frame : Frame B n (height D) a (seed vs) a q y.2.2
  localCost : time+250*size B (height D) y.2.2+charge B D n q w ≤ launchCost D n k N
  childCost : small (height D) y.2.2+reserveMarks B D n k a q=0

variable {B : Base} {k n h D N v i : ℕ} {a d : Scene} {p q : Ladder} {x : Device}
  {vs : List ℕ} {g : Save.Gains}

theorem Valid.zero (hx : Valid B D n k N a p x v) : Track.Valid B k n a (p 0) (state x.2.2 0) :=
  hx.levels 0 (Nat.succ_pos _)
theorem Valid.context (hx : Valid B D n k N a p x v) : Track.Context B n a (info n x) := by
  obtain ⟨rs,ha,_⟩ := hx.tree
  exact ⟨⟨rfl,hx.zero.marks,hx.marks,ha.result.1⟩,hx.gains⟩
theorem Valid.wide (hx : Valid B D n k N a p x v) : Ruler.Wide D n k := hx.tree.choose_spec.1.wide
theorem Valid.limits (hx : Valid B D n k N a p x v) : Ruler.Limits B n k N := hx.tree.choose_spec.1.limits
theorem Valid.fits (hx : Valid B D n k N a p x v) : B.X.card ≤ 2^n :=
  ((Nat.le_add_right _ _).trans hx.limits.cover).trans (hx.wide.room hx.limits.max).le
theorem Valid.base (hx : Valid B D n k N a p x v) : (p 0).r=id := by
  obtain ⟨rs,_,he⟩ := hx.tree; rw [← level_eq p (show 0 < height D from Nat.succ_pos _),he]; rfl
theorem Valid.nested (hx : Valid B D n k N a p x v) :
    Tower.Nested B.X (profile (height D) p) := by
  obtain ⟨rs,ha,he⟩ := hx.tree; rw [he]; exact ha.result.2.2.1
theorem Valid.extendsTo (hx : Valid B D n k N a p x v) :
    Tower.Extends B a.H (profile (height D) p) (Ruler.loss D (n,k)) := by
  obtain ⟨rs,ha,he⟩ := hx.tree; rw [he]; exact ha.result.2.2.2
theorem same_profile (h : ℕ) (he : ∀ i, (q i).r=(p i).r) : profile h q=profile h p :=
  congrArg (tab h) (funext he)
theorem seed_score (hb : Ruler.Limits B n k N) (hm : B.X.card ≤ 2^n) (vs : List ℕ) (h : ℕ) :
    score B n h (seed vs) ≤ h*Track.deposit n N := by
  simpa [score,seed] using sum_le_sum (s:=range h) (fun i _ => Track.score_seed hb hm (label vs i))
theorem seed_credit (B : Base) (k n h : ℕ) (g : Save.Gains) (vs : List ℕ) :
    credit B k n h (Scene.initial B g) (seed vs)=0 := by
  simp [credit,seed,Track.credit_zero]

end
end WM.Canopy
