import WeightedMatching.Epoch.Setup
namespace WM.Epoch
open Stage Finset Machine Machine.Code
open Layer (Base SetE Arc)
open Track (Scene)
open Wiring (Log applyLog)
open Save (Gains)
open Canopy (height Device Ladder)
noncomputable section

def Plan.request (c : Plan) (g : Gains) (z : Parts) : Request := ((c.n,c.d),g,z)
def Plan.unit (c : Plan) (g : Gains) (z : Parts) : SetUp := ((c.cal,c.d),g,z)
def Plan.tree (c : Plan) (g : Gains) (z : Parts) := Canopy.start c.D (canopy (c.unit g z))
def Plan.out (c : Plan) (g : Gains) (z : Parts) := setup c.D (c.unit g z)
def table {σ : Type} (a : Draft) (x : σ) : Table σ := (a.1.1,a.1.2,x)

variable {σ : Type} {c : Plan} {E : SetE} {B : Base} {g : Gains} {z : Parts}
  {y : Device} {p : Ladder} {v t w : ℕ} {s : Cable.Scene} {f : Fees} {R : Stage.Inv σ}
  {x : σ}

theorem Split.size (h : Split c E B z) : z.1.length+z.2.2.length≤c.N := by
  rw [← List.toFinset_card_of_nodup h.unique,h.vertices,h.ordinary.length]
  exact h.limits.cover
theorem Split.known (h : Split c E B z) : Knows c B (Trie.mask c.n z.1) := by
  have hv : Trie.Fits c.n z.1 := fun _ h₀ => h.limits.vertices _ (h.vertices ▸ List.mem_toFinset.mpr h₀)
  intro i hi
  rw [Trie.member_mask hv hi,← h.vertices,List.mem_toFinset]
theorem Split.ready (h : Split c E B z) (g : Gains) :
    Ready c B (Scene.initial B g) ∅ := by
  refine ⟨?_,⟨?_,?_⟩,disjoint_empty_right _,fun _ he => False.elim (notMem_empty _ he)⟩
  · rw [union_empty]; exact h.allowed
  · simp [Scene.initial]
  · simp
theorem Split.opened (h : Split c E B z) (hc : c.Sound) (g : Gains) :
    ∃ p v, Canopy.Opened B c.D c.n c.k c.N (Scene.initial B g) z.1 p v (c.tree g z)
      ((Canopy.P.start c.D).time (canopy (c.unit g z))) :=
  Canopy.start_spec hc.wide h.limits h.unique h.vertices h.ordinary.unique h.ordinary.exact g

theorem dormant (hy : Canopy.Valid B c.D c.n c.k c.N (Scene.initial B g) p y v)
    (b : Delta.Prices) :
    (c.chart B (Scene.initial B g) p).children ∅ (Delta.price c.n b)=∅ := by
  apply card_eq_zero.mp
  have hh := Atlas.Chart.count (Atlas.sound hy) ∅ (Delta.price c.n b)
  simp only [Atlas.chart,Scene.initial,card_empty,mul_zero,add_zero] at hh
  exact Nat.eq_zero_of_le_zero hh

theorem Split.clean (h : Split c E B z) (hc : c.Sound) (g : Gains) : c.child.allowed ∅ := by
  obtain ⟨p,v,hy⟩ := h.opened hc g
  have hb := (h.ready g).allowed hy.valid z.2.1.1
  rwa [dormant (c:=c) hy.valid] at hb

theorem Split.fine (h : Split c E B z) (hc : c.Sound) (g : Gains) :
    Wiring.Fine c.bits (Cable.width c.h) c.d (c.out g z).2.1 := by
  obtain ⟨p,v,hy⟩ := h.opened hc g
  exact Wiring.first_fine (Atlas.sound hy.valid) hc.room hc.fits (Atlas.Bounded.toRegular h.allowed)
    hy.valid.levels (fun _ he => h.ordinary.mem.mp he) z.2.1.1 c.d

theorem formed (h : Split c E B z) (hc : c.Sound)
    (hy : Canopy.Opened B c.D c.n c.k c.N (Scene.initial B g) z.1 p v y t)
    (hl : s c.d=Wiring.blank)
    {s' : Cable.Scene} (heq : s' c.d=applyLog (assemble c.D (c.request g z) y).2.1 s c.d)
    (hx : R ∅ (assemble c.D (c.request g z) y).2.2
      s' x w) :
    let u := assemble c.D (c.request g z) y
    full c f R B z.2.1.1 0 B.E g s' (table u x)
      (c.charge f B (Scene.initial B g) p v+w) := by
  have hr := Atlas.Bounded.toRegular h.allowed
  have hv := Node.opened hy
  have hb := Flow.unchanged hv rfl rfl
  have hm := Flow.moved hv hb
  have ht := Flow.carries_seed h.limits.vertices h.vertices h.unique hc.fits c.k g
  have hw := Wiring.initial (Atlas.sound hy.valid) hr hy.valid.levels h.ordinary hl z.2.1.1
  have hs := Priority.initial B c.D c.n c.k g z.1 hc.fits
  refine ⟨Scene.initial B g,∅,Trie.mask c.n z.1,(union_empty _).symm,rfl,rfl,h.known,
    Registry.build_valid hr h.ordinary,?_,⟨by simp [Scene.initial],by simp⟩,?_⟩
  · change (Registry.build c.n z.2.2).1.length≤_
    rw [Registry.length_build]; have := h.size; omega
  · refine ⟨p,v,_,w,⟨h.ready g,hy.valid,Priority.update hv hs,by rw [heq]; exact hw,hm.carries rfl ht,?_,rfl⟩⟩
    rw [dormant (c:=c) hy.valid]; exact hx
end
end WM.Epoch
