import BinaryNear
import Mathlib.Data.Finset.Prod

/-!
# Separate the scans of the input from the simple graph

The same costed program admits a bound in terms of the number of distinct
endpoint pairs. This connects its bound with the original m √n dependence.
Neither the support nor its cardinality is an extra input to the program.
-/
namespace BySupport
open WM WM.Near WM.Machine WM.Machine.Code
noncomputable section

def pairs (G : Instance ℝ) : Finset (ℕ × ℕ) :=
  (G.edges.map (fun e => (src e,dst e))).toFinset

def d (G : Instance ℝ) := (pairs G).card

theorem count (G : Instance ℝ) : d G ≤ G.m ∧ d G ≤ G.l * G.r := by
  have h : pairs G ⊆ (Finset.range G.l).product (Finset.range G.r) := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (G.bounds e he).1,
      Finset.mem_range.mpr (G.bounds e he).2⟩
  refine ⟨(List.toFinset_card_le _).trans_eq (List.length_map _),?_⟩
  apply (Finset.card_le_card h).trans
  exact (Finset.card_product (Finset.range G.l) (Finset.range G.r)).trans_le (by simp)

theorem shift (G : Instance ℝ) : d (shifted G) = d G := by
  unfold d pairs
  change (((G.edges.map (flipCost _)).map _).toFinset).card = _
  rw [List.map_map]
  rfl

private theorem key_bound (G : Instance ℝ) (s : Mirror.Map) :
    (Mirror.layout G.edges s).1 ≤ 2*d G := by
  have hs : (Mirror.keys G.edges).toFinset ⊆
      (pairs G).image (fun p => Direct.left p.1) ∪
      (pairs G).image (fun p => Direct.right p.2) := by
    intro i hi
    obtain ⟨e,he,h⟩ := (Mirror.keys_mem _ _).mp (List.mem_toFinset.mp hi)
    have hmem : (src e,dst e) ∈ pairs G :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)
    rcases h with h|h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hmem,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hmem,h⟩)
  apply (Mirror.assign_spec (Mirror.keys G.edges) s).size.trans_le
  apply (Finset.card_le_card hs).trans
  apply (Finset.card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add Finset.card_image_le Finset.card_image_le

def small (G : Instance ℝ) (s : Buckets) :=
  Parallel.graph G (Parallel.winners G.r G.edges s)

/-- Hashes are unnecessary. Each original endpoint pair contributes at most
two addresses, plus at most two diagonal addresses for its endpoints. -/
theorem mirror_bound (G : Instance ℝ) (s : Memory) :
    (small (Mirror.layout_spec G s.1).graph s.2.2).m ≤ 4*d G := by
  let a := Mirror.layout G.edges s.1
  let V := (Mirror.layout_spec G s.1).graph
  let H := small V s.2.2
  let L := fun p : ℕ × ℕ => Mirror.rank a.2 (Direct.left p.1)
  let R := fun p : ℕ × ℕ => Mirror.rank a.2 (Direct.right p.2)
  let A := (pairs G).image (fun p => L p * a.1 + R p)
  let B := (pairs G).image (fun p => R p * a.1 + L p)
  let D := (Finset.range a.1).image (fun i => i*a.1+i)
  let S := (H.edges.map (address H.r)).toFinset
  have hsub : S ⊆ A ∪ B ∪ D := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have hv : e ∈ Mirror.edges a G.edges := List.mem_of_mem_filter he
    have hm (e : Edge ℝ) (he : e ∈ G.edges) : (src e,dst e) ∈ pairs G :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)
    rcases Mirror.edges_mem.mp hv with ⟨f,hf,rfl⟩|⟨f,hf,rfl⟩|⟨i,hi,rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨_,hm f hf,rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_,hm f hf,rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩)
  have hn : (H.edges.map (address H.r)).Nodup := (Parallel.winners_minimal V s.2.2).simple
  have he : S.card = H.m := (List.toFinset_card_of_nodup hn).trans (List.length_map _)
  change H.m ≤ _
  rw [← he]
  apply (Finset.card_le_card hsub).trans
  apply (Finset.card_union_le _ _).trans
  have hA : A.card ≤ d G := Finset.card_image_le
  have hB : B.card ≤ d G := Finset.card_image_le
  have hD : D.card ≤ 2*d G := (Finset.card_image_le.trans_eq
    (Finset.card_range _)).trans (key_bound G s.1)
  have := Finset.card_union_le A B
  omega

variable {p C : ℕ} {f : Solver} {a : Code ℝ f}

private theorem feasible_time (a : Code ℝ f) (G : Instance ℝ) (s : Buckets) :
    (P.feasible a).time G.input s ≤ a.time (small G s).input + 500*(G.m+1) := by
  have hw := Parallel.P.collapse_time G.input s
  change Parallel.P.collapse.time G.input s ≤ 403*G.m+54 at hw
  change _ ≤ a.time (G.input.1,(Parallel.collapse G.input s).1) + _
  unfold P.feasible
  ram_time
  omega

theorem best_time (h : Minimizes a p C) (G : Instance ℝ) (s : Memory) :
    ∃ x, Cost p (C * 4^(p+1)) (d G) x ∧
      (P.best a).time G.input s ≤ x + 5000*(G.m+1) := by
  let b := Mirror.layout_spec G s.1
  let H := b.graph
  let V := small H s.2.2
  have hp := b.liftPerfect (Matching.nil _)
  have hq := Parallel.winners_minimal H s.2.2
  have ht := (h V hq.simple ⟨_,hq.perfect hp⟩).2
  have hv : V.m ≤ 4*d G := mirror_bound G s
  refine ⟨a.time V.input,ht.resize (by omega),?_⟩
  have ho := (feasible_spec h H ⟨_,hp⟩ s.2.2).1
  have h₁ := Mirror.P.originals_time G.edges s.2.1
  have h₂ := Mirror.P.built_time G s.1
  have h₃ := (Mirror.P.decode_time ho (Mirror.originals G.edges s.2.1)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ b.graph_size) _)
  have h₄ := feasible_time a H s.2.2
  have hh : H.m ≤ 4*G.m := b.graph_size
  change Mirror.P.decode.time (feasible f (Mirror.built G.edges s.1).1 s.2.2).1
    (Mirror.originals G.edges s.2.1) ≤ _ at h₃
  change Mirror.P.originals.time G.edges s.2.1 ≤ 50*G.m+5 at h₁
  change (P.feasible a).time (Mirror.built G.edges s.1).1 s.2.2 ≤ a.time V.input + _ at h₄
  unfold P.best Driver.P.free Cmd.onInput
  ram_time
  simp only [Instance.input] at h₄ ⊢
  omega

def factor (p C : ℕ) := 2^p * (C * 4^(p+1) + C * 4^(p+1))

theorem both_time (h : Minimizes a p C) (G : Instance ℝ) (s : Memory) :
    ∃ x, Cost p (factor p C) (d G) x ∧
      (P.both a).time G.input s ≤ x + 11000*(G.m+1) := by
  let m := best f G.input s
  let r := best f (shifted G).input m.2
  obtain ⟨x,hx,hx'⟩ := best_time h G s
  obtain ⟨y,hy,hy'⟩ := best_time h (shifted G) m.2
  rw [shift] at hy
  rw [shifted_size] at hy'
  refine ⟨x+y,hx.add hy,?_⟩
  have hr : r.1.length ≤ (shifted G).m :=
    (best_spec h (shifted G) m.2).1.1.length_le_edges
  rw [shifted_size] at hr
  apply (P.both_time a G.input s).trans
  change _ + (P.best a).time (shifted G).input m.2 +
    200*G.m + 145*r.1.length + 250 ≤ _
  omega


/-- A fixed plan pays a linear scan on every input record. Only the
distinct pairs appear in the superlinear term. -/
theorem uniform (t : Plan) :
    ∃ C : ℕ, 0 < C ∧ ∀ ε : ℝ, 1 ≤ (t.p:ℝ)*ε →
      ∀ (G : Instance ℝ) (s : Memory),
        (((BinaryNear.binaryProgram t).observe G.input s).time : ℝ) ≤
          (C:ℝ) * (1 + (G.m:ℝ) + (d G:ℝ)^(1+ε)) := by
  obtain ⟨A,h⟩ := BinaryNear.solves t
  let K := 4 * factor t.p A
  refine ⟨K + 11000,by omega,fun ε hp G s => ?_⟩
  obtain ⟨x,hx,ht⟩ := both_time h G s
  have hT : (((BinaryNear.binaryProgram t).observe G.input s).time:ℝ) ≤
      (x:ℝ) + 11000*((G.m:ℝ)+1) := by
    change ((P.both (BinaryNear.P.choose t)).time G.input s : ℝ) ≤ _
    exact_mod_cast ht
  apply hT.trans
  have hi : (x:ℝ) ≤ (K:ℝ) * (1 + (d G:ℝ)^(1+ε)) := hx.real t.ppos hp
  apply (add_le_add_right hi _).trans
  push_cast
  have hq := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) (d G)) (1+ε)
  nlinarith only [hq, mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) G.m)]

private theorem min_square (G : Instance ℝ) :
    d G ≤ min G.m G.n ^ 2 := by
  obtain ⟨hm,hn⟩ := count G
  rw [sq]
  rcases le_total G.m G.n with h|h
  · rw [min_eq_left h]
    exact hm.trans (by nlinarith)
  · rw [min_eq_right h]
    exact hn.trans (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _))

private theorem scale (G : Instance ℝ) {ε : ℝ} (hε : 0 < ε) :
    1 + (G.m:ℝ) + (d G:ℝ)^(1+ε/2) ≤
      2 * (1 + (G.m:ℝ) * (↑(min G.m G.n):ℝ)^ε) := by
  let j := min G.m G.n
  have h₁ : (G.m:ℝ) ≤ (G.m:ℝ)*(j:ℝ)^ε := by
    by_cases hm : G.m = 0
    · simp [hm]
    have hn : 0 < G.n := by
      obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil (l:=G.edges) (by
        intro he
        apply hm
        exact List.length_eq_zero_iff.mpr he)
      have := (G.bounds e he).1
      unfold Instance.n
      omega
    have hj : (1:ℝ) ≤ (j:ℝ) := Nat.one_le_cast.mpr (by unfold j; omega)
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hj hε.le)
  have hd : (d G:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast min_square G
  have he := Real.rpow_le_rpow (Nat.cast_nonneg (d G)) hd
    (show 0 ≤ ε/2 by positivity)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg j),show ((2:ℕ):ℝ)*(ε/2)=ε by push_cast; ring] at he
  have h₂ := mul_le_mul (Nat.cast_le (α:=ℝ) |>.mpr (count G).1) he
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  rw [Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by positivity),Real.rpow_one]
  change _ ≤ 2 * (1 + (G.m:ℝ) * (j:ℝ)^ε)
  linarith only [h₁,h₂]

/-- A single fixed plan satisfies both the original vertex-dependent
bound and the strengthened estimate on graphs with parallel edges.
For the latter choose k so that 2 k ε ≥ 1. -/
theorem both_scales (t : Plan) :
    ∃ C : ℕ, 0 < C ∧ ∀ (G : Instance ℝ) (s : Memory),
      let T : ℝ := ((BinaryNear.binaryProgram t).observe G.input s).time
      T ≤ (C:ℝ) * (1 + (G.m:ℝ) * Real.sqrt (G.n:ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → 1 ≤ ((2*t.k:ℕ):ℝ)*ε →
        T ≤ (C:ℝ) * (1 + (G.m:ℝ) + (d G:ℝ)^(1+ε/2)) ∧
        T ≤ (C:ℝ) * (1 + (G.m:ℝ) * (↑(min G.m G.n):ℝ)^ε) := by
  obtain ⟨A,hA,h⟩ := uniform t
  refine ⟨A*2,by omega,fun G s => ?_⟩
  intro T
  have hv (ε : ℝ) (hε : 0 < ε) (he : 1 ≤ ((2*t.k:ℕ):ℝ)*ε) :
      T ≤ ((A*2:ℕ):ℝ) * (1 + (G.m:ℝ) + (d G:ℝ)^(1+ε/2)) ∧
      T ≤ ((A*2:ℕ):ℝ) * (1 + (G.m:ℝ) * (↑(min G.m G.n):ℝ)^ε) := by
    have hp : 1 ≤ (t.p:ℝ)*(ε/2) := by
      unfold Plan.p
      push_cast at he ⊢
      linarith only [he]
    have ht := h _ hp G s
    constructor
    · exact ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity))
    · rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
      exact ht.trans (mul_le_mul_of_nonneg_left (scale G hε) (Nat.cast_nonneg A))
  refine ⟨?_,hv⟩
  have ht := (hv (1/2) (by norm_num) (by
    have hk : (1:ℝ) ≤ (t.k:ℝ) := Nat.one_le_cast.mpr t.pos
    push_cast
    linarith only [hk])).2
  rw [Real.sqrt_eq_rpow]
  exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (min_le_right _ _)) (by norm_num)) (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _))

end
end BySupport
#print axioms BySupport.both_scales
