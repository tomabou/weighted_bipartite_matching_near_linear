import WeightedMatching.Greedy.BatchTime
import WeightedMatching.Cut.ScanTime
import WeightedMatching.Trie.Mask

/-! Certifying a large cut by peeling one side of each outstanding
request. It suffices to stop when one quarter of all vertices is covered. -/
namespace WM.Route.Greedy
open Trie Cut Finset
abbrev Area := (ℕ × ℕ × ℕ) × List ℕ × List Edge
def keep (n : ℕ) (w : Mask) (e : Edge) :=
  !member n w e.2.1 && !member n w e.2.2
def extant (n : ℕ) (w : Mask) (e : List Edge) := e.filter (keep n w)

def has (n : ℕ) (w : Mask) (l : List ℕ) := (omitList n w l).head?.isSome
def alive (n : ℕ) (w : Mask) (r : Request) := has n w r.1.1 && has n w r.1.2
def area (x : Area) (w : Mask) (q : Report) : Scan.Input :=
  (Scan.pack q.2.1 q.2.2 .empty (omitList x.1.1 w x.2.1) (extant x.1.1 w x.2.2),
    8*x.1.2.1,x.1.2.2)

def step (x : Area) (u : List ℕ) (q : Report) :=
  if decide (x.2.1.length ≤ 4*u.length) then u
  else
    let w := mask x.1.1 u
    if alive x.1.1 w q.1 then (Scan.both (area x w q)) ++ u else u

def peel (x : Area) (q : Reports) := q.foldl (step x) []

def Done (U : Verts) (r : Request) := r.1.1.toFinset ⊆ U ∨ r.1.2.toFinset ⊆ U

structure Ground (x : Area) (D k : ℕ) : Prop where
  graph : Graph x.1.1 x.2.1.toFinset x.2.2
  nodup : x.2.1.Nodup
  range : Range x.2.1.toFinset x.2.2.toFinset unit D (8*x.1.2.1) k x.1.2.2

structure Steady (x : Area) (u : List ℕ) : Prop where
  nodup : u.Nodup
  sub : u.toFinset ⊆ x.2.1.toFinset
  limit : 8*u.length ≤ 5*x.2.1.length
  sparse : 8*x.1.2.1*cut x.2.2.toFinset u.toFinset ≤ u.length

def Maximal (x : Area) (q : Report) :=
  Detail x.1.1 (x.1.2.2+x.1.2.2) x.2.1.toFinset x.2.2.toFinset q

variable {n b R D k : ℕ} {V E : Verts} {u v a : List ℕ} {l : List Edge} {x : Area}
  {q : Report} {r : Request}

theorem extant_eq (g : Graph n V l) (hu : u.toFinset ⊆ V) :
    (extant n (mask n u) l).toFinset = induced l.toFinset (V \ u.toFinset) := by
  have hf : Fits n u := fun _ ha => g.bounded _ (hu (List.mem_toFinset.mpr ha))
  rw [extant,List.toFinset_filter,induced]
  apply filter_congr
  intro e he
  obtain ⟨hx,hy⟩ := g.closed _ he
  simp only [keep,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    member_mask hf (g.bounded _ hx),member_mask hf (g.bounded _ hy),mem_sdiff,hx,hy,
    List.mem_toFinset,true_and]

theorem Steady.length (h : Steady x u) : u.length ≤ x.2.1.length :=
  by have := h.limit; omega

theorem empty (x : Area) : Steady x [] :=
  ⟨.nil,by simp,by simp,by simp [cut,border,across]⟩

theorem Done.mono {W : Verts} (h : Done V r) (hw : V ⊆ W) : Done W r :=
  h.imp (fun a => a.trans hw) (fun a => a.trans hw)

theorem has_iff (ha : Fits n a) (hu : Fits n u) :
    has n (mask n u) a ↔ ¬a.toFinset ⊆ u.toFinset := by
  rw [has,← omit_of_sub ha hu]
  cases omitList n (mask n u) a <;> simp

theorem alive_iff (g : Ground x D k) (h : Steady x u) (hr : Legal x.2.1.toFinset r) :
    alive x.1.1 (mask x.1.1 u) r ↔ ¬Done u.toFinset r := by
  have hu : Fits x.1.1 u := fun _ ha => g.graph.bounded _ (h.sub (List.mem_toFinset.mpr ha))
  have hl : Fits x.1.1 r.1.1 := fun _ ha => g.graph.bounded _ (hr.left _ ha)
  have ht : Fits x.1.1 r.1.2 := fun _ ha => g.graph.bounded _ (hr.right _ ha)
  rw [alive,Bool.and_eq_true,has_iff hl hu,has_iff ht hu,Done,not_or]

theorem matching_area (g : Ground x D k) (h : Steady x u) (q : Report) :
    Scan.Complete (x.2.1.toFinset \ u.toFinset)
      (induced x.2.2.toFinset (x.2.1.toFinset \ u.toFinset)) unit
      (area x (mask x.1.1 u) q).1 := by
  have hu : Fits x.1.1 u := fun _ ha => g.graph.bounded _ (h.sub (List.mem_toFinset.mpr ha))
  have hf : Fits x.1.1 x.2.1 := fun _ ha => g.graph.bounded _ (List.mem_toFinset.mpr ha)
  have he := extant_eq g.graph h.sub
  have hv := omit_eq hf hu
  exact ⟨⟨induced_closed _ _,g.nodup.filter _,g.graph.nodup.filter _,(show _ ≤ _ from le_of_eq hv),(show _ ≤ _ from le_of_eq he),
    fun _ _ => by simp [area,Scan.pack,Scan.mass,lookup,unit]⟩,hv,he⟩

theorem smaller_range (g : Ground x D k) (U : Verts) (h : U ⊆ x.2.1.toFinset) :
    Range U (induced x.2.2.toFinset U) unit D (8*x.1.2.1) k x.1.2.2 :=
  ⟨g.range.degrees.sub h (induced_sub _ _),g.range.positive,g.range.ratio,
    (volume_mono _ h).trans_lt g.range.bound,g.range.radius⟩

end WM.Route.Greedy
