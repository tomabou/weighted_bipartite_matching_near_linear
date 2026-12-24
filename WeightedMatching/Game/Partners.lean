import WeightedMatching.Game.Counts
namespace WM.Route.Game
open Trie Finset
open Greedy (Pair)

def follow (n : ℕ) (z : List ℕ) (m : Links) :=
  m.filter fun a => member n (mask n z) a.1
def expand (n : ℕ) (z : List ℕ) (m : Links) :=
  z ++ (follow n z m).map Prod.snd

def Fit (n : ℕ) (V : Verts) := ∀ v ∈ V, v < 2^n

structure Copies (V : Verts) (z t : List ℕ) (m : Links) : Prop where
  nodup : t.Nodup
  contained : t.toFinset ⊆ V
  size : t.length = 2*z.length
  bound : ∀ A : Verts, 2*count z.toFinset A ≤ count t.toFinset A + cost m A

variable {V A : Verts} {p : Pair} {m : Links} {z a v : List ℕ} {n : ℕ}

theorem Fit.fits (h : Fit n V) (ha : a.toFinset ⊆ V) : Fits n a :=
  fun _ hm => h _ (ha (List.mem_toFinset.mpr hm))

theorem Split.src (h : Split V p) : p.1.toFinset ⊆ V :=
  fun v hv => (h.mem v).mpr (.inl (List.mem_toFinset.mp hv))

theorem Split.dst (h : Split V p) : p.2.toFinset ⊆ V :=
  fun v hv => (h.mem v).mpr (.inr (List.mem_toFinset.mp hv))

theorem ends_of_follow (hf : Fit n V) (hs : Split V p) (h : Response p m)
    (hz : z.toFinset ⊆ p.1.toFinset) :
    ((follow n z m).map Prod.fst).toFinset = z.toFinset ∧
    ((follow n z m).map Prod.snd).toFinset ⊆ p.2.toFinset := by
  have hm := hf.fits (hz.trans hs.src)
  constructor
  · ext v
    simp only [List.mem_toFinset,follow,List.mem_map,List.mem_filter]
    constructor
    · rintro ⟨e,⟨he,hh⟩,rfl⟩
      exact (member_mask hm (hf _ ((h.cover hs).inside _ he).1)).mp hh
    · intro hv
      have ha := hz (List.mem_toFinset.mpr hv)
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp (h.left.mem_iff.mpr (List.mem_toFinset.mp ha))
      exact ⟨e,⟨he,(member_mask hm (hf _ (hs.src ha))).mpr hv⟩,rfl⟩
  · intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact List.mem_toFinset.mpr (h.mem (List.mem_filter.mp he).1).2

theorem double (hf : Fit n V) (hs : Split V p) (h : Response p m)
    (hn : z.Nodup) (hz : z.toFinset ⊆ p.1.toFinset) :
    Copies V z (expand n z m) m ∧ ((follow n z m).map Prod.snd).toFinset ⊆ p.2.toFinset := by
  obtain ⟨he,ht⟩ := ends_of_follow hf hs h hz
  have hd := Disjoint.mono hz ht hs.disjoint
  have hm : (follow n z m).Sublist m := List.filter_sublist
  obtain ⟨hx,hy,_⟩ := List.nodup_append.mp (h.cover hs).nodup
  have hl := (hm.map Prod.fst).nodup hx
  have hr := (hm.map Prod.snd).nodup hy
  refine ⟨⟨?_,?_,?_,?_⟩,ht⟩
  · refine List.nodup_append.mpr ⟨hn,hr,?_⟩
    intro i hi j hj hij; subst j
    exact disjoint_left.mp hd (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)
  · rw [expand,List.toFinset_append]
    exact union_subset (hz.trans hs.src) (ht.trans hs.dst)
  · have ha := congrArg Finset.card he
    rw [List.toFinset_card_of_nodup hl,List.toFinset_card_of_nodup hn,List.length_map] at ha
    rw [expand,List.length_append,List.length_map,ha,two_mul]
  · intro A
    have hh := (hits_cost (follow n z m) A).1
    rw [← count_eq_hits hl,← count_eq_hits hr,he] at hh
    have hc : cost (follow n z m) A ≤ cost m A := (hm.filter _).length_le
    rw [expand,List.toFinset_append,count_union hd]
    omega

end WM.Route.Game
