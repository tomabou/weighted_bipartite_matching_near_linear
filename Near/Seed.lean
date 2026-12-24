import WeightedMatching.Engine.Loop
import WeightedMatching.Mirror.Make

/-!
The boot input supplies a demand vector. It need not describe edges of the
current graph. In particular the diagonal can be used again after deletion.
The existential feasibility premise is used only in the termination proof.
-/
namespace WM.Near
open Root
noncomputable section

def seed (r : ℕ) : ListE := (List.range r).map Mirror.diag

@[simp] theorem seed_length (r : ℕ) : (seed r).length = r := by simp [seed]

variable {n w L M K : ℕ} {G : Graph}

theorem balanced (hp : ∃ E, Perfect G E) : G.l = G.r := by
  obtain ⟨_,h⟩ := hp
  obtain ⟨h₁,h₂⟩ := h.toMatching.perfect_iff.mp h
  exact h₁.symm.trans h₂

theorem seed_legal (a : Layout G n w L M K) (hp : ∃ E, Perfect G E) :
    linear n (graph G.r (seed G.r)) := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have hr := List.mem_range.mp hi
  have hl : i < G.l := (balanced hp).symm ▸ hr
  obtain ⟨Y,hY⟩ := hp
  obtain ⟨e,he,he'⟩ := List.mem_map.mp (hY.coverL i hl)
  obtain ⟨f,hf,hf'⟩ := List.mem_map.mp (hY.coverR i hr)
  change Direct.left i < 2^n ∧ Direct.right i < 2^n
  exact ⟨he' ▸ (a.ends (hY.sub he)).1, hf' ▸ (a.ends (hY.sub hf)).2⟩

theorem seed_value (hp : ∃ E, Perfect G E) (q : Scale.Vec ℕ) :
    ((graph G.r (seed G.r)).map (value q)).sum =
      (Scale.bipartite G).demand (Direct.split q) := by
  simp only [graph,seed,List.map_map]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  change (∑ i ∈ Finset.range G.r, (1:ℝ) * ((Direct.split q).1 i - (Direct.split q).2 i)) =
    (∑ i ∈ Finset.range G.l, (Direct.split q).1 i) - ∑ i ∈ Finset.range G.r, (Direct.split q).2 i
  simp only [one_mul,Finset.sum_sub_distrib,balanced hp]

theorem seed_initial (a : Layout G n w L M K) (hp : ∃ E, Perfect G E) :
    Priced G n (Scale.State.start (Scale.bipartite G))
      (initial n G.r (seed G.r) (graph G.r G.edges)) := by
  have h : legalEdit n (graph G.r (seed G.r),graph G.r G.edges) :=
    ⟨seed_legal a hp,a.linear (List.Subset.refl _)⟩
  intro q
  have he : Flow.gain n .empty q=0 := by
    simp [Flow.gain,Scale.dot,Gain.price,Trie.price,Trie.lookup]
  rw [Root.initial,Flow.plus_all h.legal,he,zero_add,balance_effect,seed_value hp,
    graph_sum G G.edges G.nodup]
  simp only [Scale.System.gain,Scale.State.start,Scale.dot,one_mul]; rfl

end
end WM.Near
namespace WM.Engine
open Root Machine Machine.Code Near
open Stage (Store Impl Fees)
noncomputable section
variable {A σ : Type}
variable {D : Size} {G : Graph} {f : Fees} {P : Impl A σ} {a : A} {R : Stage.Inv σ}


theorem Ready.bootSeed (e : Ready D G f P a R) (hp : ∃ E, Perfect G E) :
    let i := (D.cfg G.r,a,seed G.r,G.edges)
    ∃ v, Live D G R 0 0 (Engine.boot D.h P i) v ∧ (Engine.P.boot D.h P).time i + D.credit v ≤ D.initial f := by
  let m := seed G.r
  let z := graph G.r G.edges
  let g := initial D.n G.r m z
  let S := Scale.State.start (Scale.bipartite G)
  have hc : D.account G 0 0 S Batch.initial := Batch.initial_account e.setup
  have hv := (hc.reach.invariant e.setup).valid
  obtain ⟨k,_,ho⟩ := e.existsSpec
  have hd := ho.start (s:=Forest.base) (e.layout.allowed hv) (graph_lists e.layout.simple)
    (fun _ _ _ => rfl) g []
  have hx := Desk.Rep.start e.places D.b D.h D.t
  obtain ⟨s,v,hs,hy,ht⟩ := attach (D:=D) e.ports hx hd
  refine ⟨v,⟨S,_,s,g,hc,hy,seed_initial e.layout hp,hs⟩,?_⟩
  have hz := Root.P.graph_time G.r G.edges
  have hg := Root.P.initial_time D.n G.r m z
  have hu := Desk.P.start_time D.w G.r D.b D.h D.t G.edges
  have ha := Engine.P.boot_time D.h P (D.cfg G.r) a m G.edges
  have he := e.edges
  have hm : m.length ≤ D.M := by
    rw [show m = seed G.r from rfl,seed_length]
    exact (Nat.le_add_left _ _).trans e.layout.small
  have hl : z.length=G.edges.length := by rw [show z=graph G.r G.edges from rfl,graph,List.length_map]
  rw [hl] at hg
  have hi := Nat.mul_le_mul_left (2000*(D.n+1)) (Nat.add_le_add_right (Nat.add_le_add hm he) 1)
  have hj := Nat.mul_le_mul_left (Forest.fee D.w D.b D.h+231*D.w+520) (Nat.add_le_add_right he 1)
  simp only [m,z,g,Size.cfg,Size.initial,Size.limits,Size.t,Size.credit,Size.cost,Forest.bill] at *
  ring_nf at ht hz hg hu ha hi hj ⊢
  omega

variable {D : Size} {G : Graph} {f : Fees} {p : Impl A σ} {a : A} {R : Stage.Inv σ}
  {j r v : ℕ} {x : Memory σ D.h}

theorem Ready.loopSeed (e : Ready D G f p a R) (hp : ∃ E, Perfect G E)
    (hx : Live D G R j r x v) (k : ℕ) (hk : j+k=D.budget) :
    let i := (D.cfg G.r,a,seed G.r,G.edges)
    ∃ l, iterate (Engine.step p (D.cfg G.r) G.edges) k x=.inr l ∧ Reduced G l ∧
      (runLoop (fun z => (Engine.P.body D.h p).run (i,z)) k x).time + D.price f*r ≤
        D.credit v + (D.query f+40)*k + D.finish + D.price f*(D.F.card*D.budget) := by
  induction k generalizing j r v x with
  | zero =>
    have := (e.order hp hx).1; omega
  | succ k ih =>
    have ht := Engine.P.body_time p (D.cfg G.r,a,seed G.r,G.edges) x
    dsimp only at ht ⊢
    rcases e.step hp hx with ⟨l,he,hl,hc⟩|⟨y,d,u,he,hy,hc⟩
    · have hh := e.order hp hx
      have hm := Nat.mul_le_mul_left (D.price f) (hh.2.trans (Nat.mul_le_mul_left _ hh.1.le))
      refine ⟨l,by rw [iterate,he],hl,?_⟩
      simp only [runLoop,Code.value,he,Nat.mul_succ]
      omega
    · obtain ⟨l,ha,hl,hb⟩ := ih hy (by omega)
      refine ⟨l,by rw [iterate,he]; exact ha,hl,?_⟩
      simp only [runLoop,Code.value,he,Nat.mul_succ]
      rw [Nat.mul_add] at hb
      omega

theorem Ready.completeSeed (e : Ready D G f p a R) (hp : ∃ E, Perfect G E) :
    let i := (D.cfg G.r,a,seed G.r,G.edges)
    Reduced G (execute D.h p i) ∧ (Engine.P.execute D.h p).time i≤D.total f := by
  let i := (D.cfg G.r,a,seed G.r,G.edges)
  obtain ⟨v,hx,hb⟩ := e.bootSeed hp
  obtain ⟨l,he,hl,ht⟩ := e.loopSeed hp hx D.budget (Nat.zero_add _)
  have h : run D.h p i=.inr l := he
  refine ⟨by change Reduced G (execute D.h p i); rw [execute,h]; exact hl,?_⟩
  have hu := Engine.P.run_time p i D.h
  have hv := Engine.P.execute_time p i D.h
  have hq : fuel i.1=D.budget := rfl
  rw [hq] at hu
  unfold Size.total
  dsimp only [i] at hu hv ⊢
  omega

end
end WM.Engine
