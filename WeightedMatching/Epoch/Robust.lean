import WeightedMatching.Epoch.Active
namespace WM.Epoch
open Stage Finset Machine Machine.Code
open Layer (Base SetE Arc key)
open Oracle (Lists Arcs Scope)
open Atlas (net)
open Scale (Vec)
noncomputable section

structure Guard (c : Plan) (B : Base) (b : Delta.Prices) (r : ℝ) (E : SetE) : Prop where
  old : (net B.E).R (Delta.price c.n b) ≤ r
  all : ∀ F : SetE, (E \ F).card ≤ c.j → c.allowed F → ∀ z, r ≤ c.protectedLoss*(net F).R z

def Plan.job (c : Plan) (vs : List ℕ) (l : Arcs) : Sizing.Task :=
  (((c.n,c.k),c.N,c.j),vs,l)
def Plan.solve (c : Plan) (vs : List ℕ) (l : Arcs) := Sizing.solve c.D (c.job vs l)

structure Chosen (c : Plan) (E : SetE) (z : Protect.Result) : Prop where
  nodup : z.2.1.Nodup
  sub : z.2.1.toFinset ⊆ E
  small : z.2.1.length ≤ c.initialSize
  baseline : (net (E \ z.2.1.toFinset)).R (Delta.price c.n z.1)=z.2.2
  all : ∀ F : SetE, (E \ F).card ≤ c.j → c.allowed F → ∀ p, z.2.2 ≤ c.protectedLoss*(net F).R p

variable {c : Plan} {B : Base} {E F : SetE} {z : Protect.Result} {vs : List ℕ} {l : Arcs}
  {b : Delta.Prices} {r : ℝ}

theorem le_residual (h : (net E).pos) (hf : F ⊆ E) (p : Vec ℕ) :
    (net F).R p ≤ (net E).R p := by
  exact sum_le_sum_of_subset_of_nonneg hf fun e he _ => mul_nonneg (h _ he).le (abs_nonneg _)
theorem Guard.priced {a : Track.Scene} {p : Canopy.Ladder}
    (h : Guard c B b r E) (hs : a.H ⊆ B.E) (he : (E \ (a.H ∪ F)).card≤c.j)
    (hb : c.allowed (a.H ∪ F)) :
    (c.chart B a p).Priced F (Delta.price c.n b) r c.protectedLoss :=
  ⟨(le_residual B.pos hs _).trans h.old,h.all _ he hb,Nat.cast_nonneg _⟩

theorem encode_eq (E : SetE) (l : Arcs) : l.map (Protect.encode (net E) key)=l :=
  List.map_id l

theorem data (hc : c.Sound) (hb : c.allowed E) (hl : Lists E l) (hv : Scope c.n E vs) :
    Protect.Data (net E) l vs c.n c.k c.N c.j := by
  have h₁ : E.card≤c.m := Atlas.Bounded.card hb
  have h₂ := hc.enough
  have h₃ := hc.wide.address; have h₄ := hc.wide.log
  have h₅ : c.j≤(2^c.k)^2 := hc.spare.trans hc.max
  have h₆ : E.card≤(2^c.k)^2 := h₁.trans (hc.m_le.trans hc.max)
  have hp := (Ruler.size_pos c.k)
  refine ⟨hc.spare,by rw [hl.length]; have := hv.bound; omega,hv.unique,hv.fits,by omega,by omega,
    hc.max,hl.unique,hl.exact,hv.cover,?_,hc.budget,?_,?_,?_,?_⟩
  · exact_mod_cast (show 1≤2^c.k from hp)
  · exact_mod_cast h₅
  · change (E.card:ℝ) ≤ _; exact_mod_cast h₆
  · intro e he
    have := ((Atlas.Bounded.toRegular hb).data e he).lower
    simpa only [Ruler.size,Nat.cast_pow,Nat.cast_ofNat] using this
  · intro e he
    have := (Atlas.Bounded.upper hb he).trans hc.upper
    simpa only [Ruler.size,Nat.cast_pow,Nat.cast_ofNat] using this

theorem chosen (hc : c.Sound) (hb : c.allowed E) (hl : Lists E l) (hv : Scope c.n E vs) :
    Chosen c E (c.solve vs l) ∧ (Sizing.P.solve c.D).time (c.job vs l)≤c.priceCost := by
  have hz := Sizing.robust hc.wide.range (by have := hc.wide.log; omega) (data hc hb hl hv) key
  simp only [Sizing.input,encode_eq,Code.value] at hz
  obtain ⟨⟨a,hn,hr,he,ha⟩,ht⟩ := hz
  rw [encode_eq] at hr
  refine ⟨?_,(Nat.le_div_iff_mul_le hc.budget).mpr ht⟩
  change (c.solve vs l).2.1=a at hr
  refine ⟨hr.symm ▸ hn,by rw [hr]; exact ha.sub,?_,?_,?_⟩
  · rw [hr,← List.toFinset_card_of_nodup hn]; exact ha.card
  · rw [hr]; exact he.symm
  · intro F hF hf p
    have hd := ha.all (E \ F) sdiff_subset hF p
    have hm : E \ (E \ F) ⊆ F := by intro e hh; obtain ⟨he,hn⟩ := mem_sdiff.mp hh; exact by_contra fun hm => hn (mem_sdiff.mpr ⟨he,hm⟩)
    have h' := le_residual (Atlas.Bounded.toRegular hf).pos hm p
    change (c.solve vs l).2.2=Robust.cost (net E) a.toFinset (Delta.price c.n (c.solve vs l).1) at he
    rw [he,Plan.protectedLoss,Nat.cast_mul,Nat.cast_ofNat]
    exact hd.trans (mul_le_mul_of_nonneg_left h' (by positivity))

end
end WM.Epoch
