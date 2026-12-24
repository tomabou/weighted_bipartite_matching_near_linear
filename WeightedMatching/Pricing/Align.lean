import WeightedMatching.Pricing.Play
import WeightedMatching.Pricing.Book
namespace WM.Pricing
open Scale Expansion Finset Trie
open Route.Game (Env Frame Frames bits rounds History blocks)
noncomputable section

def reprice (n : ℕ) (b : Book) (l : Arcs) := shrink (tag n b) (quoteAt n b) l
def liftPrice (n : ℕ) (w : List ℕ) (b : Book) (j : ℕ) (q : T ℝ) :=
  tabulate n w (fun v => quoteAt n b v + price j q (tag n b v))
def align (n : ℕ) (w : List ℕ) (l : Arcs) (b : Book) :=
  liftPrice n w b (n+n) (small n (reprice n b l))
def mismatch (p y : Vec ℕ) (r : ℕ → ℕ) (z : Vec ℕ) (v : ℕ) := p v-y v+z (r v)
def incidence (l : Arcs) (f : Vec ℕ) :=
  (l.map fun e => f (src e)+f (dst e)).sum
def localFactor (x : Env) (A : ℕ) := A*loadBound x
def combined (x : Env) (A : ℕ) := localFactor x A + 8*scale x*(1+rounds x*localFactor x A)

variable {x : Env} {g d A : ℕ} {w : List ℕ} {l : Arcs} {fs : Frames}
  {n j : ℕ} {t : ℝ} {b : Book} {q : T ℝ}

theorem incidence_eq (h : History w.toFinset j (links l)) (f : Vec ℕ) :
    incidence l f = (j:ℝ)*∑ v ∈ w.toFinset, f v := by
  suffices ∀ u, History w.toFinset j u →
      (u.map fun a => f a.1+f a.2).sum = (j:ℝ)*∑ v ∈ w.toFinset, f v by
    have he := this _ h
    rw [links,List.map_map] at he; exact he
  clear h
  intro u hu
  induction hu with
  | nil => simp
  | add _ hc ih =>
    rw [List.map_append,List.sum_append,ih,← hc.sum f,Nat.cast_add,Nat.cast_one]; ring

theorem change_one (ht : 0 ≤ t) (p y z : Vec ℕ) (r : ℕ → ℕ) (e : Arc) :
    rho t (red p e-(z (r (src e))-z (r (dst e)))) ≤ rho t (red y e) +
      (rho t (mismatch p y r z (src e)) + rho t (mismatch p y r z (dst e))) := by
  rw [show red p e-(z (r (src e))-z (r (dst e))) =
      red y e - (mismatch p y r z (src e)-mismatch p y r z (dst e)) by unfold red diff mismatch; ring]
  exact (rho_sub ht _ _).trans (add_le_add le_rfl (rho_sub ht _ _))

theorem change_score (ht : 0 ≤ t) (p y z : Vec ℕ) (r : ℕ → ℕ) (l : Arcs) :
    score (shrink r p l) t z ≤ score l t y + incidence l (fun v => rho t (mismatch p y r z v)) := by
  unfold score shrink Protect.error incidence
  rw [List.map_map,← List.sum_map_add]
  exact List.sum_le_sum fun e _ => change_one ht _ _ _ _ e

theorem lift_dev (hw : Trie.Fits n w) (ht : 0 ≤ t) (y z : Vec ℕ) (a : ℝ) :
    deviation w.toFinset t (price n (liftPrice n w b j q)) y a ≤
      (∑ v ∈ w.toFinset, rho t (mismatch (quoteAt n b) y (tag n b) z v)) +
      deviation w.toFinset t (price j q ∘ tag n b) (z ∘ tag n b) a := by
  unfold deviation
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  rw [liftPrice,price_eq hw _ (List.mem_toFinset.mp hv)]
  simp only [mismatch,Function.comp_apply]
  exact le_trans (le_of_eq (congrArg (rho t) (show
    quoteAt n b v+price j q (tag n b v)-y v-a =
      quoteAt n b v-y v+z (tag n b v)+(price j q (tag n b v)-z (tag n b v)-a) by ring))) (rho_add ht _ _)

theorem Output.cover (h : Output x w l d fs) (hw : Low x w l) :
    Cover (bits x) w fs Prod.fst :=
  ⟨hw.site.fit,hw.site.nodup,h.perm,fun f hf =>
    List.length_pos_iff.mp (lt_of_lt_of_le (by decide) (h.good _ hf).1.site.pos)⟩

theorem Output.match (h : Output x w l d fs) (hw : Low x w l) (hp : Play x g)
    (u : Frame → T ℝ)
    (hu : ∀ f ∈ fs, Centers f.1.toFinset (childList x l f) (price (bits x) (u f)) A)
    (y : Vec ℕ) (ht : 0 ≤ t) :
    let s := gather (bits x) fs Prod.fst u
    ∃ z, (∑ v ∈ w.toFinset, rho t (mismatch (quoteAt (bits x) s) y (tag (bits x) s) z v)) ≤
      (localFactor x A:ℝ)*score l t y := by
  have hc := h.cover hw
  obtain ⟨z,hz⟩ := hc.shifts (fun f a => deviation f.1.toFinset t (price (bits x) (u f)) y (-a) ≤
    (A:ℝ)*score (childList x l f) t y) (fun f hf => by
      obtain ⟨a,ha⟩ := hu f hf y t ht
      exact ⟨-a,by simpa only [neg_neg] using ha⟩)
  refine ⟨z,?_⟩
  rw [hc.sum,localFactor,Nat.cast_mul,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.cost (hw.fit hp) y ht) (Nat.cast_nonneg A))
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum fun f hf => le_trans ?_ (hz f hf)
  unfold deviation
  refine le_of_eq (sum_congr rfl fun v hv => ?_)
  rw [mismatch,hc.eq_tag u hf (List.mem_toFinset.mp hv),hc.eq_price u hf (List.mem_toFinset.mp hv),sub_neg_eq_add]

theorem Output.align (h : Output x w l d fs) (hw : Low x w l) (hp : Play x g)
    (u : Frame → T ℝ)
    (hu : ∀ f ∈ fs, Centers f.1.toFinset (childList x l f) (price (bits x) (u f)) A) :
    Centers w.toFinset l (price (bits x) (Pricing.align (bits x) w l
      (gather (bits x) fs Prod.fst u))) (combined x A) := by
  intro y t ht
  let s := gather (bits x) fs Prod.fst u
  let p := quoteAt (bits x) s
  let r := tag (bits x) s
  obtain ⟨z,hz⟩ := h.match hw hp u hu y ht
  have hq : score (shrink r p l) t z ≤ ((1+rounds x*localFactor x A:ℕ):ℝ)*score l t y := by
    apply (change_score ht p y z r l).trans
    rw [incidence_eq hw.history,Nat.cast_add,Nat.cast_one,Nat.cast_mul,add_mul,one_mul,mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))
  have hc := h.cover hw
  obtain ⟨a,ha⟩ := quotient_price (hw.fit hp) (hc.toName u)
    (fun _ hi => hc.indices _ (List.mem_toFinset.mp hi)) hw.expands hp.pos p z
  refine ⟨a,(lift_dev hw.site.fit ht y z a).trans ?_⟩
  rw [combined,Nat.cast_add,Nat.cast_mul (8*scale x),add_mul,mul_assoc]
  exact add_le_add hz ((ha t ht).trans (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)))

end
end WM.Pricing
