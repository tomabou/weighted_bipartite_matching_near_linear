import BinaryNear

/-!
Two checks of the interface used by the natural-language proof.
1. A single level works for *all* the subgraphs and secondary objectives,
   and the filtering theorem includes the time spent testing the level.
2. Both large branches really occur on arbitrarily large original inputs,
   even after the entire outer preprocessing. The branch condition is true
   for every input with a sufficiently large matching, for all weights.
These consequences are downstream of the main theorem's library.
-/
namespace Branches
open WM Machine
noncomputable section

/-- Explicit form of (1), (1a), and the eventual power estimate. -/
theorem filtering (t : Near.Plan) :
    ∃ L₀, ∀ L : ℕ, L₀ ≤ L →
      Near.test t L = true ∧
      ∀ G : Instance ℝ, Simple G → (∃ M, Perfect G M) → G.m+G.n ≤ 2^L →
        let r := (BinaryNear.P.reduceAt t).run (L,G.input)
        r.val.Sublist G.edges ∧
        (∀ M, Cheapest G M ↔ Perfect G M ∧ M ⊆ r.val) ∧
        (∃ π : Scale.Biprice, ∀ e ∈ r.val, wt e = π.1 (src e) - π.2 (dst e)) ∧
        (r.time+(Near.P.test t).time L)^t.p ≤ (2^L)^(t.p+1) := by
  obtain ⟨n,hn⟩ := Near.passes_eventually t
  have hg := (Near.normal_bound t).add (Near.fee_bound t)
  obtain ⟨b,hb⟩ := (hg.cast (show max t.degree 0 ≤ t.degree by omega)).compare t.Dpos t.slack
  refine ⟨n+b,fun L hL => ⟨hn L (by omega),fun G hs hp hsize => ?_⟩⟩
  obtain ⟨hr,hπ,ht⟩ := BinaryNear.P.certified t (hn L (by omega)) G hs hp hsize
  dsimp only
  simp only [Code.value]
  refine ⟨hr.sub,fun M => ⟨fun h => ⟨h.1,hr.keep M h⟩,fun h => hr.done M h.1 h.2⟩,hπ,?_⟩
  exact (Nat.pow_le_pow_left (Nat.add_le_add ht (Near.P.test_time t L)) _).trans
    (hb L (by omega))

/-- Exact input of P.choose after the mirror construction and the
parallel-edge collapse, retaining only the part consumed by the program. -/
def prepared (i : Input ℝ) (s : Near.Memory) : Input ℝ :=
  let d := (Mirror.built i.2 s.1).1
  (d.1,(Parallel.collapse d s.2.2).1)

def usesDynamic (t : Near.Plan) (i : Input ℝ) (s : Near.Memory) : Prop :=
  Near.test t (Near.level (prepared i s)) = true ∧
  BinaryNear.choose t (prepared i s) =
    BinaryNear.solve (BinaryNear.reduceAt t) (prepared i s)

/-- Each matched original edge supplies two distinct matched records in
the mirror. Replacing them by parallel winners preserves this cardinality. -/
theorem lower (G : Instance ℝ) (s : Near.Memory) {M : Edges ℝ}
    (hm : Matching G.edges M) :
    M.length+M.length ≤ 2^Near.level (prepared G.input s) := by
  let a := Mirror.layout_spec G s.1
  let H := Parallel.graph a.graph (Parallel.winners a.graph.r a.graph.edges s.2.2)
  have hp := (Parallel.winners_minimal a.graph s.2.2).perfect (a.liftPerfect hm)
  have hc : _ ≤ H.m := hp.toMatching.length_le_edges
  simp only [Mirror.lift,List.length_map,List.length_append] at hc
  have hd : M.length+M.length ≤ H.m := le_trans (Nat.le_add_right _ _) hc
  have hi : prepared G.input s = H.input := rfl
  rw [hi]
  exact hd.trans ((Nat.le_add_right _ _).trans (Near.parameters (G:=H) ⟨_,hp⟩).1)

theorem both (t : Near.Plan) :
    ∃ N : ℕ, ∀ (G : Instance ℝ) (M : Edges ℝ), Matching G.edges M → N ≤ M.length →
      ∀ s u : Near.Memory, usesDynamic t G.input s ∧ usesDynamic t (Near.shifted G).input u := by
  obtain ⟨b,hb⟩ := Near.passes_eventually t
  have run (G : Instance ℝ) (M : Edges ℝ) (hm : Matching G.edges M)
      (h : 2^b ≤ M.length) (s : Near.Memory) : usesDynamic t G.input s := by
    have ht := h.trans ((Nat.le_add_right _ _).trans (lower G s hm))
    have he := hb _ ((Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp ht)
    exact ⟨he,if_pos he⟩
  refine ⟨2^b,fun G M hm h s u => ⟨run G M hm h s,?_⟩⟩
  exact run (Near.shifted G) _ (Near.invert_matching (Algo.bonus G.edges) hm)
    (by simpa only [Near.invert,List.length_map] using h) u

/-- The diagonal construction follows Tests/Checks.lean. Here prices
are arbitrary and the result concerns the two actual outer calls. -/
theorem unbounded (t : Near.Plan) (n : ℕ) (w : ℕ → ℝ) :
    ∃ G : Instance ℝ, n ≤ G.m ∧ Simple G ∧ Perfect G G.edges ∧
      (∀ e ∈ G.edges, wt e = w (number e)) ∧
      ∀ s u : Near.Memory, usesDynamic t G.input s ∧ usesDynamic t (Near.shifted G).input u := by
  obtain ⟨N,hN⟩ := both t
  let k := max n N
  let record := fun i : ℕ => (i,i,i,w i)
  let G : Instance ℝ := {
    l := k, r := k, edges := (List.range k).map record
    numbered := by simp [List.map_map,Function.comp_def,record,number,List.nodup_range]
    bounds := by
      intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      exact ⟨List.mem_range.mp hi,List.mem_range.mp hi⟩ }
  have hm : G.m=k := by simp [Instance.m,G]
  have hp : Perfect G G.edges := by
    refine ⟨⟨fun _ he => he,?_,?_⟩,?_,?_⟩ <;>
      simp [G,record,src,dst,List.map_map,Function.comp_def,List.nodup_range]
  have hs : Simple G := by
    change (((List.range k).map record).map (address k)).Nodup
    rw [List.map_map]
    apply List.Nodup.map _ List.nodup_range
    intro i j hij
    change i*k+i=j*k+j at hij
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) (by simpa only [Nat.mul_succ] using hij)
  refine ⟨G,hm.symm ▸ le_max_left n N,hs,hp,?_,
    hN G G.edges hp.toMatching (show N ≤ G.m from hm.symm ▸ le_max_right n N)⟩
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  rfl

end
end Branches

#print axioms Branches.filtering
#print axioms Branches.both
#print axioms Branches.unbounded
