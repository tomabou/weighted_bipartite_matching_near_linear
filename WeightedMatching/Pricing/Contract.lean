import WeightedMatching.Pricing.Partition
namespace WM.Pricing
open Scale Expansion Trie Finset
open Route.Game (numbered graph)
noncomputable section
def openArc (e : Arc) := !(decide (src e = dst e))
def contract (n : ℕ) (b : Book) (l : Arcs) := (reprice n b l).filter openArc
def extendPrice (p : Vec ℕ) (r : ℕ → ℕ) (z : Vec ℕ) : Vec ℕ := fun v => p v+z (r v)
def projected (n : ℕ) (w : T ℝ) (r : ℕ → ℕ) (p : Vec ℕ) (e : Route.Edge) : Arc :=
  (e.1,r e.2.1,r e.2.2,price n w e.1-(p e.2.1-p e.2.2))

variable {n : ℕ} {l : Arcs} {b : Book} {t : ℝ} {J : Route.Edges}

theorem numbered_map {A : Type} (hl : l.length ≤ 2^n) (b : Book) (f : ℕ → ℕ → ℝ → A) :
    ((reprice n b l).map fun e => f (src e) (dst e) (wt e)) =
    ((numbered (links l)).map fun e =>
      let a := projected n (costs n l) (tag n b) (quoteAt n b) e
      f (src a) (dst a) (wt a)) := by
  rw [numbered_eq,List.map_map,reprice,shrink,List.map_map]
  conv => lhs; rw [← entries_snd l,List.map_map]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_def,projected,channel,link,src,dst,wt,red,diff]
  rw [cost_read hl ha]; rfl

theorem received_filter {M : Type} [AddCommMonoid M] (hl : l.length ≤ 2^n) (b : Book)
    (f : ℕ → ℕ → ℝ → M) :
    ((contract n b l).map fun e => f (src e) (dst e) (wt e)).sum =
      ∑ e ∈ outside (graph (links l)) (tag n b),
        f (tag n b e.2.1) (tag n b e.2.2)
          (price n (costs n l) e.1-(quoteAt n b e.2.1-quoteAt n b e.2.2)) := by
  have hh : ∀ u : Arcs, ((u.filter openArc).map fun e => f (src e) (dst e) (wt e)).sum =
      (u.map fun e => if src e = dst e then 0 else f (src e) (dst e) (wt e)).sum := by
    intro u; induction u with
    | nil => rfl
    | cons a u ih =>
      rw [List.filter_cons,List.map_cons,List.sum_cons]
      by_cases h : src a = dst a <;> simp [openArc,h,ih]
  rw [contract,hh,numbered_map hl b (fun u v c => if u = v then 0 else f u v c),
    outside,sum_filter,graph,List.sum_toFinset _ (Route.Game.nodup _)]
  exact congrArg List.sum (List.map_congr_left fun e _ => by
    simp only [projected,src,dst,wt,ite_not])

theorem contract_size (hl : l.length ≤ 2^n) (b : Book) :
    (contract n b l).length = (outside (graph (links l)) (tag n b)).card := by
  simpa using received_filter hl b (fun _ _ _ => (1:ℕ))

theorem contract_le (n : ℕ) (b : Book) (l : Arcs) : (contract n b l).length ≤ l.length :=
  (List.length_filter_le _ _).trans (List.length_map _).le

theorem contract_score (hl : l.length ≤ 2^n) (b : Book) (t : ℝ) (z : Vec ℕ) :
    score (contract n b l) t z =
      residual n (costs n l) (outside (graph (links l)) (tag n b)) t
        (extendPrice (quoteAt n b) (tag n b) z) := by
  rw [score,Protect.error,received_filter hl b (fun u v c => rho t (c-(z u-z v))),residual]
  refine sum_congr rfl fun e he => ?_
  unfold loss extendPrice
  exact congrArg (rho t) (by ring)

theorem same_part (n : ℕ) (q : T ℝ) (J : Route.Edges) (t : ℝ)
    (p z : Vec ℕ) (r : ℕ → ℕ) :
    residual n q (internal J r) t (extendPrice p r z) = residual n q (internal J r) t p := by
  apply sum_congr rfl
  intro e he
  unfold loss extendPrice
  rw [(mem_filter.mp he).2,add_sub_add_right_eq_sub]

theorem score_lift {w : List ℕ} (h : Fits n w.toFinset l) (b : Book) (q : T ℝ) (t : ℝ) :
    score l t (price n (liftPrice n w b n q)) =
      residual n (costs n l) (internal (graph (links l)) (tag n b)) t (quoteAt n b) +
      score (contract n b l) t (price n q) := by
  rw [contract_score h.length.le,← same_part n (costs n l) (graph (links l)) t (quoteAt n b)
    (price n q) (tag n b),residual,residual,split_sum]
  change _ = residual _ _ _ _ _
  rw [residual_eq h.length.le]
  unfold score Protect.error
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  have hf : Trie.Fits n w := fun _ hv => h.bounded _ (List.mem_toFinset.mpr hv)
  rw [liftPrice,price_eq hf _ (List.mem_toFinset.mp (h.inside e he).1),
    price_eq hf _ (List.mem_toFinset.mp (h.inside e he).2)]; rfl

theorem loss_change (n : ℕ) (q : T ℝ) (ht : 0 ≤ t) (p y z : Vec ℕ)
    (r : ℕ → ℕ) (e : Route.Edge) :
    loss n q t (extendPrice p r z) e ≤ loss n q t y e +
      (rho t (mismatch p y r z e.2.1)+rho t (mismatch p y r z e.2.2)) := by
  have hh := change_one ht p y z r (readArc n q e)
  unfold loss extendPrice
  rw [show price n q e.1 - (p e.2.1 + z (r e.2.1) - (p e.2.2 + z (r e.2.2))) =
    red p (readArc n q e) - (z (r e.2.1)-z (r e.2.2)) by unfold red diff readArc wt src dst; ring]
  exact hh

theorem residual_change (n : ℕ) (q : T ℝ) (J : Route.Edges) (ht : 0 ≤ t) (p y z : Vec ℕ)
    (r : ℕ → ℕ) :
    residual n q J t (extendPrice p r z) ≤ residual n q J t y +
      endpoints J (fun v => rho t (mismatch p y r z v)) := by
  unfold residual endpoints; rw [← sum_add_distrib]
  exact sum_le_sum fun e _ => loss_change n q ht _ _ _ _ e

theorem residual_le (n : ℕ) (q : T ℝ) {J F : Route.Edges} (h : J ⊆ F) (ht : 0 ≤ t) (y : Vec ℕ) :
    residual n q J t y ≤ residual n q F t y :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => rho_nonneg ht _

end
end WM.Pricing
