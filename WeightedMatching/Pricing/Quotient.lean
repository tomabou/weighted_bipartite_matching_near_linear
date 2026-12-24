import WeightedMatching.Pricing.Aggregate
namespace WM.Pricing
open Scale Lift Expansion Finset
open Route (Verts)
open Route.Game (cost side count cross)
noncomputable section

def link (e : Arc) : ℕ × ℕ := (src e,dst e)
def links (l : Arcs) := l.map link
def shrink (r : ℕ → ℕ) (p : Vec ℕ) (l : Arcs) : Arcs :=
  l.map fun e => (number e,r (src e),r (dst e),red p e)
def mass (V : Verts) (r : ℕ → ℕ) : Vec ℕ := fun i => (V.filter fun v => r v = i).card
def pre (V : Verts) (r : ℕ → ℕ) (S : Verts) := V.filter fun v => r v ∈ S
def deviation (V : Verts) (t : ℝ) (p y : Vec ℕ) (a : ℝ) :=
  ∑ v ∈ V, rho t (p v-y v-a)
def Centers (V : Verts) (l : Arcs) (p : Vec ℕ) (A : ℕ) :=
  ∀ y t, 0 ≤ t → ∃ a, deviation V t p y a ≤ (A:ℝ)*score l t y
def qprice (n : ℕ) (l : Arcs) := Trie.price (n+n) (small n l)

variable {n K : ℕ} {V X : Verts} {r : ℕ → ℕ} {l : Arcs} {t : ℝ}

theorem score_nn (l : Arcs) (ht : 0 ≤ t) (x : Vec ℕ) : 0 ≤ score l t x :=
  List.sum_nonneg fun _ hu => by obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu; exact rho_nonneg ht _

theorem tv_eq (l : Arcs) (S : Verts) :
    tv l (indicator S) = (cost (links l) S : ℝ) := by
  induction l with
  | nil => simp [tv,cost,links]
  | cons e l ih =>
    unfold tv cost links at *
    simp only [List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases ha : src e ∈ S <;> by_cases hb : dst e ∈ S <;>
      simp [cross,link,diff,indicator,ha,hb,add_comm]

theorem tv_shrink (h : Fits n V l) (r : ℕ → ℕ) (p : Vec ℕ) (S : Verts) :
    tv (shrink r p l) (indicator S) = tv l (indicator (pre V r S)) := by
  unfold tv shrink
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  change |indicator S (r (src e))-indicator S (r (dst e))| = _
  simp [diff,indicator,pre,(h.inside _ he).1,(h.inside _ he).2]

theorem transport (h : ∀ v ∈ V, r v ∈ X) (f : Vec ℕ) :
    ∑ i ∈ X, mass V r i*f i = ∑ v ∈ V, f (r v) := by
  rw [← sum_fiberwise_of_maps_to h (fun v => f (r v))]
  refine sum_congr rfl fun i _ => ?_
  have he : ∑ v ∈ V with r v = i, f (r v) = ∑ _v ∈ V with r _v = i, f i :=
    sum_congr rfl fun v hv => congrArg f (mem_filter.mp hv).2
  rw [he,sum_const,nsmul_eq_mul]; rfl

theorem volume_eq (h : ∀ v ∈ V, r v ∈ X) {S : Verts} (hs : S ⊆ X) :
    volume S (mass V r) = ((pre V r S).card:ℝ) := by
  have hh := transport h (indicator S)
  simp only [indicator,mul_ite,mul_one,mul_zero,← Finset.sum_filter] at hh
  have he : (X.filter fun v => v ∈ S) = S := by
    ext; simp only [mem_filter,and_iff_right_iff_imp]; exact fun hv => hs hv
  rw [he,sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh

theorem total_eq (h : ∀ v ∈ V, r v ∈ X) : volume X (mass V r) = (V.card:ℝ) := by
  rw [volume_eq h (Subset.refl _),pre,Finset.filter_true_of_mem h]

theorem Fits.shrink (h : Fits n V l) (hr : ∀ v ∈ V, r v ∈ X)
    (hx : ∀ i ∈ X, i < 2^n) (p : Vec ℕ) : Fits n X (Pricing.shrink r p l) := by
  refine ⟨?_,hx,by rw [Pricing.shrink,List.length_map]; exact h.length⟩
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  exact ⟨hr _ (h.inside _ ha).1,hr _ (h.inside _ ha).2⟩

theorem quotient_expands (h : Fits n V l) (hr : ∀ v ∈ V, r v ∈ X)
    (hx : ∀ i ∈ X, i < 2^n) (he : Route.Game.Expansion V (links l) K) (hk : 0 < K)
    (p : Vec ℕ) :
    Expands (Circ.net (aggregate n (shrink r p l))) X (mass V r) (1/(K:ℝ)) := by
  intro S hs hu
  unfold Small at hu
  rw [volume_eq hr hs,total_eq hr] at hu
  have hw : 2*(pre V r S).card ≤ V.card := by exact_mod_cast hu
  have hh := he (pre V r S)
  have hs' : pre V r S ⊆ V := filter_subset _ _
  rw [side,count,inter_eq_right.mpr hs',card_sdiff_of_subset hs',min_eq_left (by omega)] at hh
  rw [volume_eq hr hs,(h.shrink hr hx p).tv,tv_shrink h,tv_eq,one_div,inv_mul_le_iff₀
    (Nat.cast_pos.mpr hk)]
  exact_mod_cast hh

theorem quotient_price (h : Fits n V l) (hr : ∀ v ∈ V, r v ∈ X)
    (hx : ∀ i ∈ X, i < 2^n) (he : Route.Game.Expansion V (links l) K) (hk : 0 < K)
    (p y : Vec ℕ) :
    ∃ a, ∀ t, 0 ≤ t →
      deviation V t (qprice n (shrink r p l) ∘ r) (y ∘ r) a ≤
        ((8*K:ℕ):ℝ)*score (shrink r p l) t y := by
  have hf := h.shrink hr hx p
  obtain ⟨a,ha⟩ := centered_price hf.pos (Circ.optimal_price hf.valid) hf.closed
    (quotient_expands h hr hx he hk p) (by positivity) (fun i _ => Nat.cast_nonneg _) y
  refine ⟨a,fun t ht => ?_⟩
  have hh := ha t ht
  unfold centers errors at hh
  rw [transport hr (fun i => rho t (_ - y i - a)),div_div_eq_mul_div,div_one] at hh
  refine hh.trans ?_
  push_cast
  linarith [mul_le_mul_of_nonneg_left (hf.error ht y) (Nat.cast_nonneg (α := ℝ) K)]

theorem base_price (h : Fits n V l) (he : Route.Game.Expansion V (links l) K) (hk : 0 < K) :
    Centers V l (qprice n l) (8*K) := by
  intro y t ht
  have hl : shrink id 0 l = l := by
    simp [shrink,red,diff,number,src,dst,wt]
  obtain ⟨a,ha⟩ := quotient_price h (fun _ hv => hv) h.bounded he hk 0 y (r := id)
  rw [hl] at ha
  exact ⟨a,ha t ht⟩

end
end WM.Pricing
