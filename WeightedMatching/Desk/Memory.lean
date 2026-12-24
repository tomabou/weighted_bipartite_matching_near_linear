import WeightedMatching.Root.Pulse

/-! The edge table stores only the most recent explicit coordinate and
the coefficient. Its keys are exactly the monitored output addresses. -/
namespace WM.Forest
noncomputable section
theorem Rep.congr {n b h : ℕ} {s : Cable.Scene} {R T : Raws} {D : Table} {x : SetUp h}
    (hx : Rep n b h s R D x) (he : ∀ i<2^n, R i=T i) : Rep n b h s T D x := by
  obtain ⟨f,hf,hs⟩ := hx.sync
  refine ⟨fun i hi => (hx.stored i hi).trans (he i hi),f,hf,fun c hc => ?_⟩
  have ht := hs _ hc
  exact ⟨ht.valid.congr he,ht.links,ht.counts⟩
end
end WM.Forest

namespace WM.Desk
open Root
open Forest (SetUp Table Raws Raw)
open Cable (Scene)
noncomputable section

abbrev File := Trie.T Cell
abbrev Mem (h : ℕ) := SetUp h × File
abbrev Plan := Item × Option Cell
abbrev Plans := List Plan

def threshold (t : ℝ) (i : ℕ) (u : Cell) := (i,0-t/u.2.2)
def raws (w : ℕ) (t : ℝ) (v : File) : Raws := fun i => (Trie.get w v i).map (threshold t i)
def Hold (w b : ℕ) {h : ℕ} (s : Scene) (t : ℝ) (D : Table) (x : Mem h) :=
  Forest.Rep w b h s (raws w t x.2) D x.1
def empty (b h : ℕ) : Mem h := (Forest.empty b h,.empty)
def install (w r : ℕ) {h : ℕ} (t : ℝ) (x : Mem h) (p : Plan) : Mem h :=
  let i := loc r p.1
  (Forest.reset w x.1 i (p.2.map (threshold t i)),Trie.set Trie.first w x.2 i p.2)
def store (w r : ℕ) {h : ℕ} (t : ℝ) (x : Mem h) (l : Plans) : Mem h :=
  l.foldr (fun p y => install w r t y p) x
def updates (l : ListE) (u : Item → Option Cell) := l.map fun e => (e,u e)
def Untouched (r : ℕ) (l : ListE) (i : ℕ) := ∀ e ∈ l, loc r e≠i

structure Applied (w r : ℕ) {h : ℕ} (l : ListE) (u : Item → Option Cell)
    (D D' : Table) (x y : Mem h) : Prop where
  put : ∀ e ∈ l, Trie.get w y.2 (loc r e)=u e ∧ D' (loc r e)=0
  same : ∀ i<2^w, Untouched r l i → Trie.get w y.2 i=Trie.get w x.2 i ∧ D' i=D i

variable {G : Graph} {w b h i r : ℕ} {s : Scene} {t : ℝ} {D : Table} {x : Mem h}
  {l : ListE}

theorem aligned (w : ℕ) (t : ℝ) (v : File) : Forest.Aligned w (raws w t v) := by
  intro i _ k a he
  obtain ⟨c,_,hc⟩ := Option.map_eq_some_iff.mp he
  exact congrArg Prod.fst hc

theorem Hold.empty (w b h : ℕ) (t : ℝ) : Hold w b Forest.base t 0 (empty b h) := by
  apply (Forest.Rep.empty w b h).congr; simp [raws,Desk.empty]

theorem Hold.install (hx : Hold w b s t D x) {p : Plan} (hi : loc r p.1<2^w) :
    Hold w b s t (Forest.clears D (loc r p.1)) (install w r t x p) := by
  apply (Forest.Rep.reset hx hi (p.2.map (threshold t (loc r p.1)))).congr
  intro j hj
  simp only [Desk.install,raws,Trie.get_set _ _ _ hi hj,Wire.patch]
  split
  · next he => rw [he]
  · rfl

theorem Hold.store (hx : Hold w b s t D x) (a : Places G w) (hl : l ⊆ G.edges)
    (u : Item → Option Cell) :
    let y := store w G.r t x (updates l u)
    ∃ D', Hold w b s t D' y ∧ Applied w G.r l u D D' x y := by
  induction l with
  | nil => exact ⟨D,hx,⟨by simp,fun _ _ _ => ⟨rfl,rfl⟩⟩⟩
  | cons e l ih =>
    obtain ⟨hm,hs⟩ := List.cons_subset.mp hl
    obtain ⟨T,hy,ha⟩ := ih hs
    let y := Desk.store w G.r t x (updates l u)
    have hi := a.fits _ hm
    refine ⟨_,hy.install (p:=(e,u e)) hi,?_,?_⟩
    · intro f hf
      have hj := a.fits _ (hl hf)
      change Trie.get w (Trie.set Trie.first w y.2 (loc G.r e) (u e)) (loc G.r f)=u f ∧
        Forest.clears T (loc G.r e) (loc G.r f)=0
      rw [Trie.get_set _ _ _ hi hj,Forest.clears]
      by_cases he : f=e
      · subst f; simp
      · have hn : loc G.r f ≠ loc G.r e := fun h => he (a.inj (hl hf) hm h)
        rw [if_neg hn,if_neg hn]
        exact ha.put f ((List.mem_cons.mp hf).resolve_left he)
    · intro j hj hn
      have he := (hn e List.mem_cons_self).symm
      change Trie.get w (Trie.set Trie.first w y.2 (loc G.r e) (u e)) j=Trie.get w x.2 j ∧
        Forest.clears T (loc G.r e) j=D j
      rw [Trie.get_set _ _ _ hi hj,Forest.clears,if_neg he,if_neg he]
      exact ha.same j hj (fun _ h => hn _ (List.mem_cons_of_mem _ h))

end
end WM.Desk
