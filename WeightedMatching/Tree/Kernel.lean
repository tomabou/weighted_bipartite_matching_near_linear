import WeightedMatching.Problem
import Mathlib.Data.List.Sort

/-!
# Denotation of the small-graph kernel

Arc records contain an edge identifier, endpoints, oriented cost, and
capacity. Charges list vertex contributions to the gain functional.
Each key in the label table has the form (vertex, representative, price).
Duplicate keys agree, so a scan can use the last occurrence.
-/
namespace WM.Tree

abbrev Arc (W : Type) := Edge W × W
abbrev Charges (W : Type) := List (ℕ × W)
abbrev Record (W : Type) := ℕ × ℕ × W
abbrev Records (W : Type) := List (Record W)
abbrev KernelIn (W : Type) := List (Arc W) × Charges W
/-- Direction (including sign), absolute numerator, denominator. -/
abbrev Candidate (W : Type) := Records W × W × W
/-- Price, residual bound and best direction. -/
abbrev KernelOut (W : Type) := Records W × W × Candidate W

namespace K
variable {W : Type}

def keys (I : KernelIn W) : List ℕ :=
  I.1.foldl (fun a e => src e.1 :: dst e.1 :: a) (I.2.map Prod.fst)

variable [Zero W]

def blank (vs : List ℕ) : Records W := vs.map fun i => (i,i,0)

def lookup (t : Records W) (u : ℕ) : ℕ × W :=
  t.foldl (fun a r => if decide (r.1 = u) then r.2 else a) (u,0)

def val (t : Records W) (u : ℕ) : W := (lookup t u).2

variable [Add W] [Sub W]

def update (i j : ℕ) (d : W) (r : Record W) : Record W :=
  if decide (r.2.1 = i) then (r.1,j,r.2.2+d) else r

def attach (t : Records W) (ab : (ℕ × W) × ℕ × W) (x : W) : Records W :=
  if decide (ab.1.1 = ab.2.1) then t else
    t.map (update ab.1.1 ab.2.1 (x - (ab.1.2 - ab.2.2)))

variable [One W]

/-- `none` runs the original costs, `some f` runs the f-th unit column. -/
def data (f : Option ℕ) (e : Arc W) : W :=
  f.elim (wt e.1) (fun i => if decide (i = number e.1) then 1 else 0)

def connect (f : Option ℕ) (t : Records W) (e : Arc W) : Records W :=
  attach t (lookup t (src e.1),lookup t (dst e.1)) (data f e)

def build (l : List (Arc W)) (vs : List ℕ) (f : Option ℕ) : Records W :=
  l.foldl (connect f) (blank vs)

def dropAt (t : Records W) (e : Arc W) := val t (src e.1) - val t (dst e.1)

variable [Mul W] [LinearOrder W]

def mag (x : W) : W := if decide (0 ≤ x) then x else 0-x

def measure (l : List (Arc W)) (t : Records W) (price : Bool) : W :=
  l.foldl (fun a e =>
    a + e.2 * mag ((if price then wt e.1 else 0) - dropAt t e)) 0

def evaluate (g : Charges W) (t : Records W) : W :=
  g.foldl (fun a z => a + z.2 * val t z.1) 0

def negate (t : Records W) : Records W := t.map fun r => (r.1,r.2.1,0-r.2.2)

def orient (t : Records W) (n d : W) : Candidate W :=
  if decide (0 ≤ n) then (t,n,d) else (negate t,0-n,d)

def assess (I : KernelIn W) (t : Records W) : Candidate W :=
  orient t (evaluate I.2 t) (measure I.1 t false)

/-- A zero denominator is never selected. Equal scores do not replace
an earlier candidate. The initial candidate is the zero direction. -/
def better (a b : Candidate W) : Candidate W :=
  if decide (b.2.2 ≤ 0) then a else
    if decide (b.2.1 * a.2.2 ≤ a.2.1 * b.2.2) then a else b

def winner (l : List (Candidate W)) : Candidate W := l.foldl better ([],0,1)

def directions (I : KernelIn W) (vs : List ℕ) : Candidate W :=
  winner (I.1.map fun e => assess I (build I.1 vs (some (number e.1))))

def sortedKernel (I : KernelIn W) : KernelOut W :=
  let vs := keys I
  let t := build I.1 vs none
  (t,measure I.1 t true,directions I vs)

def sort (l : List (Arc W)) : List (Arc W) :=
  l.insertionSort (fun a b => b.2 ≤ a.2)

def solve (I : KernelIn W) := sortedKernel (sort I.1, I.2)

end K
end WM.Tree
