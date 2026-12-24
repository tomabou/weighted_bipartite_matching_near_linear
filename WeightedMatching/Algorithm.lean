import WeightedMatching.Code
import WeightedMatching.Forest

/-!
# Deterministic successive shortest augmentations

These are the denotations indexing the machine programs. A row stores an
original edge, its current slack, a reference to an alternative for its
left endpoint, and the visit bit for its right endpoint. This removes the
need to initialise arrays of length equal to the ambient vertex counts.
-/
namespace WM
open Machine

abbrev Row (W : Type) := Edge W × W × Option (Edges W) × Bool
abbrev Phase (W : Type) := W × List (Row W)
abbrev Stage (W : Type) := Phase W × Edges W
abbrev Result (W : Type) := Sum (Stage W) (Edges W)

namespace Algo
variable {W : Type}

def slack (r : Row W) := r.2.1
def path (r : Row W) := r.2.2.1
def seen (r : Row W) := r.2.2.2

def covered (M : Edges W) (u : ℕ) : Bool :=
  M.foldl (fun b e => b || decide (src e = u)) false

def mate (M : Edges W) (v : ℕ) : Option (Edge W) :=
  M.foldl (fun a e => if decide (dst e = v) then some e else a) none

def reset (M : Edges W) (s : Phase W) : Phase W :=
  (s.1, s.2.map fun r =>
    (r.1, slack r, if covered M (src r.1) then none else some M, false))

def extendRow (m : Edge W) (Q : Edges W) (r : Row W) : Row W :=
  (r.1, slack r, if decide (src r.1 = src m) then some Q else path r,
    decide (dst r.1 = dst m) || seen r)

def extend (m : Edge W) (Q : Edges W) (s : Phase W) : Phase W :=
  (s.1, s.2.map (extendRow m Q))

def eligible (r : Row W) : Bool := (path r).isSome && !(seen r)

variable [LinearOrder W]

/-- Keep the earliest minimum on ties. -/
def select (a : Option (Row W)) (r : Row W) : Option (Row W) :=
  if eligible r then
    a.elim (some r) (fun b => if decide (slack b ≤ slack r) then a else some r)
  else a

def closest (rs : List (Row W)) : Option (Row W) := rs.foldl select none

variable [Add W] [Sub W]

def updateRow (d : W) (r : Row W) : Row W :=
  let t := if (path r).isSome then slack r - d else slack r
  (r.1, if seen r then t + d else t, path r, seen r)

def shift (d : W) (s : Phase W) : Phase W :=
  (s.1 - d, s.2.map (updateRow d))

/-- One search step. If the next price decrease would reach zero,
the current matching is already optimal for the free-size problem. -/
def takeRow (M : Edges W) (s : Phase W) (r : Row W) : Sum (Phase W) (Result W) :=
  if decide (s.1 ≤ slack r) then .inr (.inr M)
  else
    let t := shift (slack r) s
    let P := (path r).getD []
    (mate M (dst r.1)).elim
      (.inr (.inl (t, r.1 :: P)))
      (fun m => .inl (extend m (r.1 :: removeAt P (dst r.1)) t))

def step (M : Edges W) (s : Phase W) : Sum (Phase W) (Result W) :=
  (closest s.2).elim (.inr (.inr M)) (takeRow M s)

/-- The two cases where fuel runs out are totalised explicitly.
The proofs will show that neither default is reached. -/
def round (fuel : ℕ) (s : Stage W) : Result W :=
  (iterate (step s.2) fuel (reset s.2 s.1)).elim (fun _ => .inr s.2) id

def finish (fuel : ℕ) (s : Stage W) : Edges W :=
  (iterate (round fuel) fuel s).elim Prod.snd id

def seed (E : Edges W) (c : Edge W → W) (mu : W) : Stage W :=
  ((mu, E.map fun e => (e, mu - c e, none, false)), [])

variable [Zero W]

def highest (E : Edges W) (c : Edge W → W) : W :=
  E.foldl (fun t e => if decide (c e ≤ t) then t else c e) 0

def maximize (G : Instance W) (c : Edge W → W) : Edges W :=
  finish (G.cap + 1) (seed G.edges c (highest G.edges c))

end Algo
end WM
