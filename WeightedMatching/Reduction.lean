import WeightedMatching.Problem
/-! Interface between weighted edge deletion and unweighted feasibility.
The returned edges always retain their original input numbers. -/
namespace WM

variable {W : Type} {G : Instance W} {E M : Edges W}

def Instance.restrict (G : Instance W) {E : Edges W} (hs : E.Sublist G.edges) : Instance W where
  l := G.l
  r := G.r
  edges := E
  numbered := G.numbered.sublist (hs.map _)
  bounds e h := G.bounds e (hs.subset h)

theorem perfect_restrict (hs : E.Sublist G.edges) :
    Perfect (G.restrict hs) M ↔ Perfect G M ∧ M ⊆ E := by
  constructor
  · exact fun h => ⟨⟨⟨h.sub.trans hs.subset,h.left,h.right⟩,h.coverL,h.coverR⟩,h.sub⟩
  · exact fun ⟨h,hm⟩ => ⟨⟨hm,h.left,h.right⟩,h.coverL,h.coverR⟩

variable [AddCommMonoid W] [LE W]

structure Reduced (G : Instance W) (E : Edges W) : Prop where
  sub : E.Sublist G.edges
  keep : ∀ M, Cheapest G M → M ⊆ E
  done : ∀ M, Perfect G M → M ⊆ E → Cheapest G M

theorem Reduced.witness (h : Reduced G E) (hc : Cheapest G M) :
    Perfect (G.restrict h.sub) M :=
  (perfect_restrict h.sub).mpr ⟨hc.1,h.keep _ hc⟩

theorem Reduced.cheapest (h : Reduced G E) (hp : Perfect (G.restrict h.sub) M) :
    Cheapest G M :=
  (perfect_restrict h.sub).mp hp |>.elim (h.done _)

end WM
