import WeightedMatching.Tower.Link
namespace WM.Tower
open Layer Route.Refine Finset Machine Machine.Code
open Route.Patch (only)
noncomputable section

abbrev Profile := List Owners
abbrev Messages := List (List Notice)
abbrev Stack := List State
abbrev Output := Stack × Messages
abbrev Task := (Environment × Stack) × Arc × List Notice
def beside (y : Step) (z : Output) : Output := (y.1::z.1,y.2::z.2)
def blank : State := ((.empty,.empty),0,.empty,.empty)
def next (u : Environment) : Environment :=
  ((u.1.1,u.1.2.1,u.1.2.2.1,u.1.2.2.2/u.1.1.2),u.2)
def upper (u : Opening) (y : Step) : Opening :=
  ((next u.1.1,0,u.1.2.2),y.2)
def step (u : Task) : Removal := ((u.1.1,u.1.2.head?.getD blank),u.2)
def higher (u : Task) (y : Step) : Task := ((next u.1.1,u.1.2.tail),u.2.1,y.2)
def beginAll (g d : ℕ) : ℕ → Opening → Output
  | 0,_ => ([],[])
  | h+1,u =>
    let y := launch g d u
    beside y (beginAll g d h (upper u y))
def deleteAll (g d : ℕ) : ℕ → Task → Output
  | 0,_ => ([],[])
  | h+1,u =>
    let y := update g d (step u)
    beside y (deleteAll g d h (higher u y))

inductive Changes (X : Route.Verts) (n : ℕ) : Profile → Messages → Profile → Prop where
  | nil : Changes X n [] [] []
  | cons {r q rs qs l ms} (event : Trace X n r l q) (tail : Changes X n rs ms qs) :
      Changes X n (r::rs) (l::ms) (q::qs)

def Done (N : ℕ) (G : Model) := ∀ e ∈ G.E, 2*G.a.θ*N < G.copies e

inductive Plan (N : ℕ) : Model → ℕ → Prop where
  | top {G} (done : Done N G) : Plan N G 0
  | push {G J h} (size : Budget G N) (ratio : Next G J) (rest : Plan N J h) : Plan N G (h+1)

/-- The profile lists the coarser partitions of the original atoms.
No statistical counters or proofs are stored by the machine. -/
inductive Held (N : ℕ) (H : SetE) : Model → ℕ → Owners → ℕ → Stack → Profile → ℕ → Prop where
  | top {G r d} (done : Done N G) (empty : active H r=∅) : Held N H G 0 r d [] [] 0
  | push {G J h r u d x xs rs v} (size : Budget G N) (ratio : Next G J)
      (here : Stable G N H r x u) (bound : Link G H u.f d)
      (rest : Held N H J h (u.s ∘ r) d xs rs v) :
      Held N H G (h+1) r u.d (x::xs) ((u.s ∘ r)::rs) (balance G N r x u + v)

variable {G J : Model} {H : SetE} {N h d v : ℕ} {r : Owners} {xs : Stack} {rs : Profile}

theorem Done.empty (ha : Done N G) (hs : H ⊆ G.E) (hi : small G N H r d) : active H r=∅ := by
  refine eq_empty_of_forall_notMem (fun e he => ?_)
  have hh := ha e (hs (active_sub _ _ he))
  have := mass_mono G.copies (singleton_subset_iff.mpr he)
  simp only [mass,sum_singleton] at this
  unfold small used mass at hi; omega

theorem Held.length (h : Held N H G k r d xs rs v) : rs.length=k := by
  induction h <;> simp [*]

theorem Next.env (h : Next G J) (I : Layer.Index) : next (G.env I)=J.env I := by
  simp [next,Model.env,Model.param,Route.Block.Setup.index,h.setup,h.bits,h.ratio]

end
end WM.Tower
