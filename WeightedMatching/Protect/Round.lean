import WeightedMatching.Protect.Quote

/-! One full halving step. The stored table is read back at the
next scale, and need only agree with the formal result on the listed
vertices. -/
namespace WM.Protect
open Scale Robust Lift Expansion Machine Trie Tree
noncomputable section

abbrev Params := ℕ × ℝ × Trie.T ℝ × Trie.T ℝ
abbrev Jump := Request × Trie.T ℝ × Trie.T ℝ

def params (x : Jump) : Params := (x.1.1.1.1.1,x.1.2,x.2)
def base (d : Params) (v : ℕ) :=
  let p := price d.1 d.2.2.1 v
  let f := price d.1 d.2.2.2 v
  let y := origin d.1 (2*d.2.1) (p-f)
  (f+y,mark (2*d.2.1) (p-f) y)

def profile (d : Params) (T : ℝ) (e : Arc ℝ) : Events.Row :=
  let a := base d (src e.1)
  let b := base d (dst e.1)
  (Robust.slope (e.2/T) d.2.1,wt e.1-(a.1-b.1),a.2,b.2)

def whenAt (x : Jump) :=
  let E := x.1.1.1.2.2
  let T := x.1.1.2.2
  let d := params x
  Events.choose d.1 (2*d.2.1) (E.map (profile d T))

def shifted (d : Params) (ξ : ℝ) (v : ℕ) :=
  let a := base d v
  if a.2 ≤ ξ then a.1 + 2*d.2.1 else a.1

def jump (x : Jump) := tabulate (params x).1 x.1.1.1.2.1 (shifted (params x) (whenAt x))

def offset (n : ℕ) (t : ℝ) (p f : Trie.T ℝ) : Vec ℕ :=
  fun v => origin n (2*t) (price n p v - price n f v)

theorem shifted_eq (n : ℕ) (t : ℝ) (p f : Trie.T ℝ) (ξ : ℝ) :
    shifted (n,t,p,f) ξ = rounded (2*t) (price n p) (price n f) (offset n t p f) ξ := by
  funext v
  simp only [shifted,base,rounded,snap,offset,← not_le]
  split_ifs <;> ring1

variable {ι : Type} {G : Net ι ℕ} {l : List ι} {vs : VS} {n L N k A : ℕ}
  {T t : ℝ} {p f : Trie.T ℝ} {u : Vec ι}

theorem when_eq (key : ι → ℕ) (θ : ℝ) :
    whenAt (((job G l vs key n L N k A,θ,T),t),p,f) =
      Events.shift n l G (scaled G T) t (price n p) (price n f) (offset n t p f) := by
  simp only [whenAt,params,job,List.map_map,Events.shift]
  rfl

theorem stage_eq {a b : Vec ℕ} {X : Finset ℕ} (hc : Closed G X)
    (he : ∀ v ∈ X, a v = b v) (t : ℝ) (u : Vec ι) :
    stage G u t a = stage G u t b := by
  refine Finset.sum_congr rfl fun e hx => ?_
  obtain ⟨hv,hw⟩ := hc _ hx
  simp only [Net.res,Ends.B,he _ hv,he _ hw]

theorem jump_step [DecidableEq ι] (h : Data G l vs n L N k) (key : ι → ℕ) (θ : ℝ)
    {j : ℕ} (hT : 0 < T) (ht : 0 < t)
    (hd : ∀ v ∈ vs.toFinset, |price n p v-price n f v| < 2^n*(2*t))
    (hp : Chain G (scaled G T) A k j (2*t) (price n p))
    (hf : Common G (scaled G T) A k t (price n f)) :
    let q := price n (jump (((job G l vs key n L N k A,θ,T),t),p,f))
    Chain G (scaled G T) A k (j+1) t q ∧ ∀ v ∈ vs.toFinset, |q v-price n p v| ≤ 2*t := by
  let r := offset n t p f
  have hg : Grid vs.toFinset (2*t) (price n p) (price n f) r :=
    ⟨by positivity, fun _ hv => origin_aligned _ (hd _ hv)⟩
  have hu : ∀ e ∈ G.E, 0 ≤ scaled G T e :=
    fun _ he => div_nonneg (h.size.pos _ he).le hT.le
  let ξ := Events.shift n l G (scaled G T) t (price n p) (price n f) r
  let q := price n (jump (((job G l vs key n L N k A,θ,T),t),p,f))
  have he : ∀ v ∈ vs.toFinset, q v = rounded (2*t) (price n p) (price n f) r ξ v := by
    intro v hv
    rw [show q v = shifted (n,t,p,f) (whenAt (((job G l vs key n L N k A,θ,T),t),p,f)) v from
      price_eq h.fields _ (List.mem_toFinset.mp hv),when_eq,shifted_eq]
  obtain ⟨h₀,h₁,hm⟩ := Events.values h.nodup h.all h.edge_len h.ends hg (scaled G T)
  constructor
  · apply Chain.choose hp hf hg h.ends hu
    intro z hz
    rw [stage_eq h.ends he]
    exact hm z (hg.range _ hz).1 (hg.range _ hz).2
  · intro v hv
    change |q v-price n p v| ≤ 2*t
    rw [he v hv]
    have hh := (hg.aligned _ hv).remainder (ξ := ξ) ⟨h₀,h₁⟩
    change 0 ≤ ξ at h₀
    change ξ < 2*t at h₁
    simp only [rounded,abs_le]
    constructor <;> linarith only [hh,h₀,h₁]

end
end WM.Protect
