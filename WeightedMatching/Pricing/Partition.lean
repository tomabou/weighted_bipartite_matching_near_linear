import WeightedMatching.Pricing.Cluster

/-! Partition identities for a multigraph with distinct occurrence indices. -/
namespace WM.Pricing
open Scale Finset Trie
open Route (Verts)
open Route.Cut (induced Closed degree)
noncomputable section

def internal (J : Route.Edges) (r : ℕ → ℕ) := J.filter fun e => r e.2.1 = r e.2.2
def outside (J : Route.Edges) (r : ℕ → ℕ) := J.filter fun e => r e.2.1 ≠ r e.2.2
def endpoints (J : Route.Edges) (f : Vec ℕ) := ∑ e ∈ J, (f e.2.1+f e.2.2)

variable {M A : Type} {J : Route.Edges} {V : Verts} {r : ℕ → ℕ} {v : ℕ}
  {u : List A} {f : A → List ℕ} {n : ℕ} {w : List ℕ}

theorem split_sum [AddCommMonoid M] (J : Route.Edges) (r : ℕ → ℕ) (h : Route.Edge → M) :
    ∑ e ∈ internal J r, h e + ∑ e ∈ outside J r, h e = ∑ e ∈ J, h e :=
  sum_filter_add_sum_filter_not _ _ _

theorem split_count (J : Route.Edges) (r : ℕ → ℕ) :
    (internal J r).card+(outside J r).card = J.card :=
  by simpa using split_sum J r (fun _ => (1:ℕ))

theorem split_degree (J : Route.Edges) (r : ℕ → ℕ) (v : ℕ) :
    degree (internal J r) v + degree (outside J r) v = degree J v := by
  simp only [Route.Shard.degree_eq]; exact split_sum J r _

theorem ends_eq (h : Closed V J) (f : Vec ℕ) :
    endpoints J f = ∑ v ∈ V, (degree J v:ℝ)*f v := by
  simp only [endpoints,Route.Shard.degree_eq,Nat.cast_sum,Nat.cast_add,Nat.cast_ite,
    Nat.cast_zero,Nat.cast_one,sum_mul]
  rw [sum_comm (s := V)]
  refine sum_congr rfl fun e he => ?_
  simp [add_mul,ite_mul,sum_add_distrib,(h _ he).1,(h _ he).2]

theorem internal_sub (J : Route.Edges) (r : ℕ → ℕ) : internal J r ⊆ J := filter_subset _ _
theorem outside_sub (J : Route.Edges) (r : ℕ → ℕ) : outside J r ⊆ J := filter_subset _ _

namespace Cover
variable (h : Cover n w u f)
include h

theorem nodup_names : (names u f).Nodup := by
  apply List.pairwise_map.mpr
  apply (List.nodup_flatMap.mp h.nodup_all).2.imp_of_mem
  intro a b ha hb hd he
  exact List.disjoint_left.mp hd (h.rep ha) (he.symm ▸ h.rep hb)

theorem induced_sub (p : A → T ℝ) {a : A} (ha : a ∈ u) :
    induced J (f a).toFinset ⊆ internal J (tag n (gather n u f p)) := by
  intro e he
  obtain ⟨hj,hl,hr⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hj,(h.eq_tag p ha (List.mem_toFinset.mp hl)).trans
    (h.eq_tag p ha (List.mem_toFinset.mp hr)).symm⟩

theorem outgoing (p : A → T ℝ) {a : A} (ha : a ∈ u) (v : ℕ) :
    degree (outside J (tag n (gather n u f p))) v ≤ Route.Shard.external J (f a).toFinset v := by
  have hh := split_degree J (tag n (gather n u f p)) v
  have := Route.Cut.degree_mono (h.induced_sub (J := J) p ha) v
  unfold Route.Shard.external; omega

theorem edges (hc : Closed w.toFinset J) (p : A → T ℝ) {a : A} (ha : a ∈ u) :
    let r := tag n (gather n u f p)
    ((internal J r).filter fun e => r e.2.1 = label (f a)) = induced J (f a).toFinset := by
  let r := tag n (gather n u f p)
  ext e
  constructor
  · intro he
    obtain ⟨h1,hr⟩ := mem_filter.mp he
    obtain ⟨hJ,heq⟩ := mem_filter.mp h1
    obtain ⟨hu,hv⟩ := hc _ hJ
    exact mem_filter.mpr ⟨hJ,List.mem_toFinset.mpr ((h.equal p ha (List.mem_toFinset.mp hu)).mp hr),
      List.mem_toFinset.mpr ((h.equal p ha (List.mem_toFinset.mp hv)).mp (heq.symm.trans hr))⟩
  · intro he
    exact mem_filter.mpr ⟨h.induced_sub p ha he,
      h.eq_tag p ha (List.mem_toFinset.mp (mem_filter.mp he).2.1)⟩

theorem edge_sum [AddCommMonoid M] (hc : Closed w.toFinset J) (p : A → T ℝ) (g : Route.Edge → M) :
    ∑ e ∈ internal J (tag n (gather n u f p)), g e =
      (u.map fun a => ∑ e ∈ induced J (f a).toFinset, g e).sum := by
  let r := tag n (gather n u f p)
  have hm : ∀ e ∈ internal J r, r e.2.1 ∈ (names u f).toFinset :=
    fun _ he => h.toName p _ (hc _ (mem_filter.mp he).1).1
  rw [← sum_fiberwise_of_maps_to (g := fun e => r e.2.1) hm g,List.sum_toFinset _ h.nodup_names,
    names,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  exact sum_congr (h.edges hc p ha) (by intros; rfl)

theorem edge_count (hc : Closed w.toFinset J) (p : A → T ℝ) :
    (internal J (tag n (gather n u f p))).card =
      (u.map fun a => (induced J (f a).toFinset).card).sum := by
  simpa only [sum_const,smul_eq_mul,mul_one] using h.edge_sum hc p (fun _ => (1:ℕ))
end Cover
end
end WM.Pricing
