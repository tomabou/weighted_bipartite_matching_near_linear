import Near.Reduce

/-!
A stronger output guarantee for the dynamic reduction.
All output edges, including redundant ones, are gradients of one price.
No price is computed by an extra step of the calling program.
-/
namespace WM.BinaryNear
open Near Machine Root
noncomputable section

def Potential (l : EList) :=
  ∃ p : Scale.Biprice, ∀ e ∈ l, wt e = p.1 (src e) - p.2 (dst e)

open Engine Stage
variable {A σ : Type} {D : Engine.Size} {G : Graph} {f : Fees} {p : Impl A σ}
  {a : A} {R : Stage.Inv σ} {j r v : ℕ} {x : Engine.Memory σ D.h} {l : EList}

theorem exit (e : Engine.Ready D G f p a R) (hp : ∃ m, Perfect G m)
    (hx : Live D G R j r x v)
    (hn : step p (D.cfg G.r) G.edges x = .inr l) : Potential l := by
  obtain ⟨S,m,s,g,hc,hy,hg,hx⟩ := hx
  obtain ⟨ht,q,ha,hd⟩ := e.answer hp hc hg hx
  unfold step at hn
  dsimp only at hn
  split at hn
  · rename_i hh
    have hz : q.gamma=0 := le_antisymm (ha.value.symm.trans_le (of_decide_eq_true hh)) ha.nonneg
    have zero := ha.answer.price.zero ((hc.reach.invariant e.setup).valid.pos e.setup.pos) hz
    rw [← Sum.inr.inj hn]
    refine ⟨Direct.split q.p,fun b hb => ?_⟩
    have hb' : b ∈ S.live := by rw [← hy.solution]; exact List.mem_toFinset.mpr hb
    exact sub_eq_zero.mp (zero b hb')
  · contradiction

theorem iteration (e : Engine.Ready D G f p a R) (hp : ∃ m, Perfect G m)
    (hx : Live D G R j r x v) (k : ℕ)
    (hn : iterate (step p (D.cfg G.r) G.edges) k x = .inr l) : Potential l := by
  induction k generalizing j r x v with
  | zero => contradiction
  | succ k ih =>
    rw [iterate] at hn
    rcases e.step hp hx with ⟨u,he,_⟩|⟨y,d,w,he,hy,_⟩
    · rw [he] at hn
      exact exit e hp hx (he.trans hn)
    · rw [he] at hn
      exact ih hy hn

theorem engine (e : Engine.Ready D G f p a R) (hp : ∃ m, Perfect G m) :
    Potential (execute D.h p (D.cfg G.r,a,seed G.r,G.edges)) := by
  obtain ⟨v,hx,_⟩ := e.bootSeed hp
  obtain ⟨l,he,_⟩ := e.loopSeed hp hx D.budget (Nat.zero_add _)
  have h : Engine.run D.h p (D.cfg G.r,a,seed G.r,G.edges) = .inr l := he
  rw [execute,h]
  exact iteration e hp hx _ he

end
end WM.BinaryNear
