import WeightedMatching.EntryTime
import WeightedMatching.Reduction
import WeightedMatching.Scale.Bipartite

/-! Small-size branch. Stop the proven successive-augmentation algorithm
after exactly q augmentations. The table of slacks then describes a
subgraph whose perfect matchings are precisely the optimal ones. -/
namespace WM.Tight
open Machine Algo

variable {W : Type} [AddCommGroup W] [LinearOrder W] [One W] [IsOrderedAddMonoid W]
  {M N : Edges W} {u : Phase W} {s : Stage W} {k : ℕ} {G : Instance W}

omit [One W] [IsOrderedAddMonoid W] in
theorem unchanged (h : step M u=.inr (.inr N)) : N=M := by
  unfold step at h
  cases he : closest u.2 with
  | none => rw [he] at h; exact (Sum.inr.inj (Sum.inr.inj h)).symm
  | some r =>
    rw [he] at h
    change takeRow M u r=.inr (.inr N) at h
    unfold takeRow at h; split at h
    · exact (Sum.inr.inj (Sum.inr.inj h)).symm
    · cases hm : mate M (dst r.1) <;> rw [hm] at h <;> cases h

omit [One W] [IsOrderedAddMonoid W] in
theorem same (h : iterate (step M) k u=.inr (.inr N)) : N=M := by
  induction k generalizing u with
  | zero => contradiction
  | succ k ih =>
    rw [iterate] at h
    cases he : step M u with
    | inl v => rw [he] at h; exact ih h
    | inr r => rw [he] at h; cases h; exact unchanged he

omit [One W] [IsOrderedAddMonoid W] in
theorem round_same (h : Algo.round k s=.inr N) : N=s.2 := by
  unfold Algo.round at h
  cases he : iterate (step s.2) k (reset s.2 s.1) with
  | inl a => rw [he] at h; exact (Sum.inr.inj h).symm
  | inr r => rw [he] at h; change r=.inr N at h; exact same (he.trans (congrArg Sum.inr h))

def score (E : Edges W) := adjusted (bonus E)

theorem augment (hone : 0<(1:W)) (hp : Perfect G M)
    (hs : Ready G.edges (score G.edges) s) (hk : s.2.length+k=G.cap) :
    ∃ t, iterate (Algo.round (G.cap+1)) k s=.inl t ∧ Ready G.edges (score G.edges) t ∧
      Perfect G t.2 := by
  obtain ⟨hl,hr⟩ := hp.toMatching.perfect_iff.mp hp
  have hm := hp.toMatching.length_le_edges
  have hcap : G.cap=M.length := by unfold Instance.cap Instance.m; omega
  induction k generalizing s with
  | zero =>
    exact ⟨s,rfl,hs,hs.matching.perfect_iff.mpr ⟨by omega,by omega⟩⟩
  | succ k ih =>
    have hy := round_spec hs (Nat.lt_succ_of_le hs.matching.length_le_cap)
    rw [iterate]
    cases he : Algo.round (G.cap+1) s with
    | inl y =>
      rw [he] at hy
      have hlen : y.2.length=s.2.length+1 := hy.2
      exact ih hy.1 (by omega)
    | inr N =>
      rw [he] at hy
      obtain ⟨p,hd,hz⟩ := hy
      have hn := bonus_perfect hone (hd.optimal hz) hp
      have := (hn.toMatching.perfect_iff.mp hn).1
      have := congrArg List.length (round_same he)
      omega

def tight (s : Stage W) : Edges W := (s.1.2.filter (fun r => decide (slack r≤0))).map Prod.fst
def search (k : ℕ) (s : Stage W) :=
  (iterate (Algo.round k) (k-1) s).elim tight id
def prepare (l : Edges W) := seed l (score l) (highest l (score l))
def reduce (x : Input W) := search (Program.budget x) (prepare x.2)

omit [One W] [IsOrderedAddMonoid W] in
theorem tight_eq (s : Stage W) (E : Edges W) (c : Edge W → W) (p : Prices W) (f : Forest W)
    (hs : s.1=board E c p f) : tight s=E.filter fun e => decide (p.slack c e≤0) := by
  rw [tight,hs,board]; simp only [List.filter_map,List.map_map,Function.comp_def,row,slack]
  exact List.map_id _

end WM.Tight
