import WeightedMatching.Desk.Memory
namespace WM.Desk
open Root
open Forest (Table colors)
open Cable (Scene Wave Legal)
open Wiring (Log Safe applyLog)
noncomputable section
def entry (S : State) (u : Cells) (e : Item) : Cell := (e,u.saved e,S.w e)
def Vacant (G : Graph) (S : State) (i : ℕ) := ∀ e ∈ S.live, loc G.r e≠i

structure Rep (G : Graph) (w b : ℕ) {h : ℕ} (t : ℝ) (S : State) (u : Cells)
    (s : Scene) (x : Mem h) : Prop where
  places : Places G w
  sub : S.live ⊆ (Scale.bipartite G).edges
  present : ∀ e ∈ S.live, Trie.get w x.2 (loc G.r e)=some (entry S u e)
  absent : ∀ i<2^w, Vacant G S i → Trie.get w x.2 i=none
  holds : ∃ D, Hold w b s t D x ∧ ∀ e ∈ S.live, D (loc G.r e)=u.C e

def start (w r b h : ℕ) (t : ℝ) (l : ListE) : Mem h :=
  store w r t (empty b h) (l.map fun e => (e,some (e,1,1)))
def change (w b : ℕ) {h : ℕ} (x : Mem h) (l : Log) : Mem h :=
  (Forest.changes w b x.1 l,x.2)
def send (w b : ℕ) {h : ℕ} (x : Mem h) (z : ℝ × Wave) : Mem h :=
  (Forest.send w b x.1 z.1 z.2,x.2)
def solution (w r : ℕ) (v : File) (l : ListE) := l.filter (fun e => (Trie.get w v (loc r e)).isSome)

variable {G : Graph} {w b h i : ℕ} {t : ℝ} {S : State} {u : Cells} {s : Scene} {x : Mem h}
  {e : Item}

theorem Rep.inside (hx : Rep G w b t S u s x) (he : e ∈ S.live) : e ∈ G.edges :=
  List.mem_toFinset.mp (hx.sub he)
theorem Rep.index (hx : Rep G w b t S u s x) (he : e ∈ S.live) : loc G.r e<2^w :=
  hx.places.fits _ (hx.inside he)
theorem Rep.length (hx : Rep G w b t S u s x) : x.1.2.length=b^h := by
  obtain ⟨_,hh,_⟩ := hx.holds; exact Forest.Rep.length hh
theorem Rep.free (hx : Rep G w b t S u s x) (he : e ∈ G.edges) (hn : e ∉ S.live) :
    Vacant G S (loc G.r e) :=
  fun _ hf h => hn (hx.places.inj he (hx.inside hf) h.symm ▸ hf)

theorem Rep.start (a : Places G w) (b h : ℕ) (t : ℝ) :
    Rep G w b t (Scale.State.start (Scale.bipartite G)) Batch.initial Forest.base
      (start w G.r b h t G.edges) := by
  obtain ⟨D,hh,ha⟩ := (Hold.empty w b h t).store a (List.Subset.refl _)
    (fun e => some (e,1,1))
  refine ⟨a,Finset.Subset.refl _,fun e he => (ha.put e (List.mem_toFinset.mp he)).1,?_,
    D,hh,fun e he => (ha.put e (List.mem_toFinset.mp he)).2⟩
  intro i hi hn
  exact (ha.same _ hi (fun _ he => hn _ (List.mem_toFinset.mpr he))).1.trans (Trie.get_empty ..)

theorem Rep.change (hx : Rep G w b t S u s x) {l : Log} (hl : Safe w b 0 h l) :
    Rep G w b t S u (applyLog l s) (change w b x l) := by
  obtain ⟨D,hh,hv⟩ := hx.holds
  exact ⟨hx.places,hx.sub,hx.present,hx.absent,D,Forest.Rep.changes hh hl,hv⟩

theorem Rep.send (hx : Rep G w b t S u s x) {z : ℝ × Wave} (hz : Legal w 0 h z.2) :
    Rep G w b t S (Batch.add u (sent G.r b s z)) s (send w b x z) := by
  obtain ⟨D,hh,hv⟩ := hx.holds
  refine ⟨hx.places,hx.sub,hx.present,hx.absent,_,Forest.Rep.send hh hz z.1,fun e he => ?_⟩
  rw [Pi.add_apply,hv _ he]; rfl

theorem Rep.read (hx : Rep G w b t S u s x) (he : e ∈ S.live) :
    u.saved e + Forest.read w x.1 (loc G.r e) = Batch.read (colors b h) u e := by
  obtain ⟨D,hh,hv⟩ := hx.holds
  rw [Forest.Rep.read hh (hx.index he),hv _ he]; rfl

theorem Rep.solution (hx : Rep G w b t S u s x) :
    (solution w G.r x.2 G.edges).toFinset=S.live := by
  ext e; rw [Desk.solution,List.mem_toFinset,List.mem_filter]
  constructor
  · rintro ⟨he,hp⟩
    by_contra hn
    rw [hx.absent _ (hx.places.fits _ he) (hx.free he hn)] at hp
    contradiction
  · intro he; exact ⟨hx.inside he,by rw [hx.present _ he]; rfl⟩

theorem Rep.final (hx : Rep G w b t S u s x) {L M K j : ℕ} {q : Root.Query}
    (hp : ∃ P, Perfect G P) (a : Scale.Setup (Scale.bipartite G) L M K)
    (r : Scale.Reach (Scale.bipartite G) M K j S)
    (hq : Scale.Answer (Scale.bipartite G) K S q) (hz : q.gamma=0) :
    Reduced G (Desk.solution w G.r x.2 G.edges) := by
  obtain ⟨_,_,hk,hh⟩ := Scale.matching_iteration hp a r
  refine ⟨List.filter_sublist,?_,?_⟩
  · intro E ho e he; apply List.mem_toFinset.mp; rw [hx.solution]
    exact hk E ho (List.mem_toFinset.mpr he)
  · intro E he hs; apply hh q hq hz E he; rw [← hx.solution]
    exact fun _ hm => List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hm))

end
end WM.Desk
