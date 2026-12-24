import WeightedMatching.Forest.Collect
import WeightedMatching.Direct.Query
import WeightedMatching.Parallel.Correct
import WeightedMatching.Stage.Replay

/-! Connect a simple input to the dynamic problem. Original edge numbers
are arbitrary. The internal address is obtained from the endpoints only. -/
namespace WM.Root
open Scale Finset
open Layer (Arc SetE)
noncomputable section

abbrev Item := Edge ℝ
abbrev ListE := Edges ℝ
abbrev Graph := Instance ℝ
abbrev Group := Finset Item
abbrev State := Scale.State Item
abbrev Cells := Batch.Store Item ℕ
abbrev Query := Scale.Query Biprice
abbrev Cell := Direct.Cell ℝ

def loc (r : ℕ) (e : Item) := Cable.out (address r e)
def arc (r : ℕ) (e : Item) (a : ℝ) : Arc :=
  ((address r e,Direct.left (src e),Direct.right (dst e),wt e),a)
def paint (r : ℕ) (S : State) (e : Item) := arc r e (S.w e)
def image (r : ℕ) (S : State) := S.live.image (paint r S)
def graph (r : ℕ) (l : ListE) := l.map (fun e => arc r e 1)
def view (q : Oracle.Q) : Query := ⟨Direct.split q.p,q.gamma,Direct.split q.d,q.J⟩

structure Places (G : Graph) (w : ℕ) : Prop where
  simple : Simple G
  fits : ∀ e ∈ G.edges, loc G.r e<2^w

structure Layout (G : Graph) (n w L M K : ℕ) : Prop where
  simple : Simple G
  setup : Setup (bipartite G) L M K
  small : G.n≤M
  wide : 2*L+1≤Ruler.digits n
  room : Cable.room w n

variable {G : Graph} {n w L M K : ℕ} {e f : Item} {S : State}

theorem Places.inj (a : Places G w) (he : e ∈ G.edges) (hf : f ∈ G.edges)
    (h : loc G.r e=loc G.r f) : e=f :=
  List.inj_on_of_nodup_map a.simple he hf (Cable.out_eq.mp h)

theorem address_bound (he : e ∈ G.edges) : address G.r e<G.l*G.r := by
  obtain ⟨hu,hv⟩ := G.bounds _ he
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right G.r hu)
  rw [address,Nat.succ_mul]; exact Nat.add_lt_add_left hv _

theorem Layout.key (a : Layout G n w L M K) (he : e ∈ G.edges) :
    address G.r e < 2^Ruler.digits n := by
  have hh := a.small
  unfold Instance.n at hh
  apply (address_bound he).trans_le
  apply le_trans (Nat.mul_le_mul (show G.l≤M by omega) (show G.r≤M by omega))
  rw [a.setup.size,← pow_add]
  have := a.wide; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Layout.places (a : Layout G n w L M K) : Places G w :=
  ⟨a.simple,fun _ he => a.room.out_lt ((a.key he).trans_le (Atlas.base_lt _))⟩

theorem Layout.ends (a : Layout G n w L M K) (he : e ∈ G.edges) :
    Direct.left (src e)<2^n ∧ Direct.right (dst e)<2^n := by
  have hl : 2*M≤2^n := by
    rw [a.setup.size,← pow_succ']
    have := a.wide; have := Atlas.digits_le n
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hh := a.small
  unfold Instance.n at hh
  obtain ⟨hu,hv⟩ := G.bounds _ he
  unfold Direct.left Direct.right; omega

theorem injective (hs : Simple G) (h : S.live ⊆ (bipartite G).edges) :
    Set.InjOn (paint G.r S) ↑S.live :=
  fun _ he _ hf heq => List.inj_on_of_nodup_map hs (List.mem_toFinset.mp (h he))
    (List.mem_toFinset.mp (h hf)) (congrArg Layer.key heq)

theorem Layout.allowed (a : Layout G n w L M K) (v : Valid (bipartite G) M K S) :
    Atlas.Bounded n L M (5*(Ruler.size L:ℝ)) (image G.r S) := by
  have hc := (card_le_card v.sub).trans a.setup.card
  have he : Ruler.size L=M := a.setup.size.symm
  constructor
  · constructor
    · intro x hx y hy hk
      obtain ⟨e,hex,rfl⟩ := mem_image.mp hx
      obtain ⟨f,hfy,rfl⟩ := mem_image.mp hy
      exact congrArg (paint G.r S) (List.inj_on_of_nodup_map a.simple
        (List.mem_toFinset.mp (v.sub hex)) (List.mem_toFinset.mp (v.sub hfy)) hk)
    · intro x hx
      obtain ⟨e,hex,rfl⟩ := mem_image.mp hx
      have hm := List.mem_toFinset.mp (v.sub hex)
      refine ⟨a.key hm,(a.ends hm).1,(a.ends hm).2,?_⟩
      rw [he]; apply le_trans _ (v.lower _ hex)
      have := a.setup.pos
      exact one_div_le_one_div_of_le (by positivity) (by
        rw [pow_succ' (M:ℝ) 4]; exact mul_le_mul_of_nonneg_right (by linarith [a.setup.largeR]) (by positivity))
  · exact card_image_le.trans hc
  · rw [Save.total,image,sum_image (injective a.simple v.sub),he]
    apply le_trans (sum_le_sum (g:=fun _ => (5:ℝ)) v.upper)
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by norm_num)

theorem graph_lists (hs : Simple G) :
    Oracle.Lists (image G.r (Scale.State.start (bipartite G))) (graph G.r G.edges) := by
  refine ⟨G.nodup.map_on (fun _ he _ hf heq =>
    List.inj_on_of_nodup_map hs he hf (congrArg Layer.key heq)),?_⟩
  ext e
  simp only [graph,image,Scale.State.start,bipartite,paint,List.mem_toFinset,List.mem_map,
    mem_image]

end
end WM.Root
