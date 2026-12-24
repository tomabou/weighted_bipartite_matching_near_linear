import WeightedMatching.Protect.Choose

namespace WM.Protect
open Scale Robust Lift Expansion Machine Trie Tree
noncomputable section
variable {ι : Type} [DecidableEq ι] {G : Net ι ℕ} {a b l : List ι} {vs : VS}
  {n L N k A C : ℕ} {θ : ℝ} {F : UnitPrice} {p : Code ℝ F} {y : Vec ℕ}

theorem chosen (h : Data G l vs n L N k) (hs : Split G l a b y k A θ)
    (key : ι → ℕ) (hu : UnitBound p n L A C) (he : θ = theta (b.map (label G key y))) :
    let x := task G b vs key y n L N k A
    let r := select F x a.length
    Shows G key a n y r ∧ a.length + cap r ≤ maxSize A L k ∧
    r.2.2 ≤ cost G a.toFinset y ∧
    (0 < θ → ∀ i ≤ 12*L, a.length+cap (runTrial F x i) ≤ maxSize A L k →
      r.2.2 ≤ (runTrial F x i).2.2) := by
  have hlen : a.length ≤ maxSize A L k := by
    have ht := hs.first.small
    rw [List.toFinset_card_of_nodup (List.nodup_append.mp hs.nd).1] at ht
    have hx := Nat.mul_le_mul_left A (show k+1 ≤ 2*k by have := h.budget; omega)
    unfold maxSize
    rw [add_mul,show 2*A*k = A*(2*k) by ring]
    omega
  let x := task G b vs key y n L N k A
  let z := baseline (b.map (label G key y))
  obtain ⟨hz,hc⟩ := baseline_spec hs key n
  have hr : cap z = 0 := rfl
  let c := maxSize A L k - a.length
  dsimp only [select]
  change θ = theta x.2.2 at he
  by_cases hp : 0 < θ
  · have hh : ¬theta x.2.2 ≤ 0 := by rwa [← he,not_le]
    rw [if_neg (by rw [decide_eq_true_eq]; exact hh)]
    have hf := fold (f := runTrial F x) c z (List.range (12*L+1)) (Shows G key a n y) hz
      (by rw [hr]; omega)
      (fun i _ => (trial_result h hs key hu he hp i).2.1)
    refine ⟨hf.1,?_,hf.2.2.1.trans_eq hc,fun _ i hi hh' => hf.2.2.2 i
      (List.mem_range.mpr (by omega)) ?_⟩
    · exact (Nat.add_le_add_left hf.2.1 _).trans_eq (Nat.add_sub_of_le hlen)
    · exact Nat.le_sub_of_add_le' hh'
  · rw [if_pos (decide_eq_true (show theta x.2.2 ≤ 0 by rw [← he]; exact le_of_not_gt hp))]
    exact ⟨hz,hlen,hc.le,fun ht => (hp ht).elim⟩

def Valid (G : Net ι ℕ) (key : ι → ℕ) (k A L n : ℕ) (r : Result) :=
  ∃ d : List ι, d.Nodup ∧ r.2.1 = d.map (encode G key) ∧
    r.2.2 = cost G d.toFinset (value n r) ∧
    Guarantee G k A L (value n r) d.toFinset

theorem finish (h : Data G l vs n L N k) (hs : Split G l a b y k A θ)
    (key : ι → ℕ) (hu : UnitBound p n L A C) (he : θ = theta (b.map (label G key y)))
    (ha : 0 < A) :
    let r := select F (task G b vs key y n L N k A) a.length
    ∃ d : List ι, (a++d).Nodup ∧ r.2.1 = d.map (encode G key) ∧
      r.2.2 = cost G (a++d).toFinset (addPrice n y r) ∧
      Guarantee G k A L (addPrice n y r) (a++d).toFinset := by
  obtain ⟨⟨d,hnd,hsub,hlist,hcost⟩,hcap,hbase,ht⟩ := chosen h hs key hu he
  refine ⟨d,hnd,hlist,hcost,robust h.size rfl ha hs.first ⟨hsub,?_,?_,?_⟩⟩
  · rw [List.toFinset_card_of_nodup hnd,List.length_append]
    unfold cap at hcap
    rwa [hlist,List.length_map] at hcap
  · exact hcost.ge.trans hbase
  · intro hp i hi
    obtain ⟨h₁,_,hc,hd⟩ := trial_result h hs key hu he hp i
    exact ⟨_,h₁,fun hl => hcost.ge.trans ((ht hp i hi (hc.trans_le hl)).trans_eq hd)⟩

theorem solve_correct (h : Data G l vs n L N k) (key : ι → ℕ)
    (hu : UnitBound p n L A C) (ha : 0 < A) :
    Valid G key k A L n (solve F (job G l vs key n L N k A)) := by
  obtain ⟨a,b,hs,ha',hb'⟩ := first_correct h key hu
  obtain ⟨d,hnd,hl,hc,hg⟩ := finish h hs key hu (by rw [hb']) ha
  dsimp only [solve,result,Valid,value]
  rw [ha',hb',List.length_map]
  refine ⟨a++d,hnd,?_,hc,hg⟩
  rw [List.map_append,List.map_map]
  exact congrArg (List.append _) hl

end
end WM.Protect
