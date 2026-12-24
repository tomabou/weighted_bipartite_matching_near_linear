import WeightedMatching.Pricing.Fibers
namespace WM.Pricing
open Scale Lift Expansion Trie Finset
noncomputable section
abbrev Arc := Edge ℝ
abbrev Arcs := Edges ℝ
def key (n : ℕ) (e : Arc) := src e*2^n+dst e
def bins (n : ℕ) (l : Arcs) := group (n+n) (key n) l
def reps (n : ℕ) (l : Arcs) := unique (n+n) (key n) l
def block (n : ℕ) (l : Arcs) (e : Arc) := bucket (n+n) (bins n l) (key n e)
def combine (n : ℕ) (e : Arc) (l : Arcs) : Circ.I :=
  ((key n e,src e,dst e,middle n (l.map wt)),l.length)
def item (n : ℕ) (l : Arcs) (e : Arc) := combine n e (block n l e)
def aggregate (n : ℕ) (l : Arcs) := (reps n l).map (item n l)
def small (n : ℕ) (l : Arcs) := (Circ.run (n+n) (aggregate n l)).2
def diff (x : Vec ℕ) (e : Arc) := x (src e)-x (dst e)
def red (x : Vec ℕ) (e : Arc) := wt e-diff x e
def score (l : Arcs) (t : ℝ) (x : Vec ℕ) := Protect.error l t x
def tv (l : Arcs) (x : Vec ℕ) := (l.map fun e => |diff x e|).sum

structure Fits (n : ℕ) (X : Finset ℕ) (l : Arcs) : Prop where
  inside : ∀ e ∈ l, src e ∈ X ∧ dst e ∈ X
  bounded : ∀ v ∈ X, v < 2^n
  length : l.length < 2^n

variable {n : ℕ} {l : Arcs} {X : Finset ℕ} {e f : Arc} {t : ℝ}

theorem Fits.key_bound (h : Fits n X l) : Bounded (n+n) (key n) l :=
  fun _ he => pair_lt (h.bounded _ (h.inside _ he).1) (h.bounded _ (h.inside _ he).2)
theorem Fits.sub (h : Fits n X l) : (reps n l).Sublist l := (representatives h.key_bound).1
theorem Fits.keys (h : Fits n X l) : ((reps n l).map (key n)).Nodup :=
  (representatives h.key_bound).2.1
theorem Fits.perm (h : Fits n X l) : ((reps n l).flatMap (block n l)).Perm l := group_perm h.key_bound
theorem Fits.block_eq (h : Fits n X l) (he : e ∈ reps n l) :
    block n l e = segment (key n) l (key n e) := bucket_group h.key_bound (h.key_bound _ (h.sub.subset he))
theorem Fits.member (h : Fits n X l) (he : e ∈ reps n l) : e ∈ block n l e := by
  rw [h.block_eq he]; simp [segment,h.sub.subset he]
theorem Fits.block_length (h : Fits n X l) (he : e ∈ reps n l) : (block n l e).length ≤ l.length := by
  rw [h.block_eq he]; exact List.length_filter_le _ _
theorem Fits.ends (h : Fits n X l) (he : e ∈ reps n l) (hf : f ∈ block n l e) :
    src f = src e ∧ dst f = dst e := by
  rw [h.block_eq he] at hf
  obtain ⟨ha,hb⟩ := List.mem_filter.mp hf
  exact pair_inj (h.bounded _ (h.inside _ ha).2) (h.bounded _ (h.inside _ (h.sub.subset he)).2)
    (of_decide_eq_true hb)

theorem Fits.valid (h : Fits n X l) : Circ.Fit (n+n) (aggregate n l) := by
  constructor
  · rw [aggregate,List.map_map]; exact h.keys
  · intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    have hh := h.sub.subset he
    have hp : 2^n ≤ 2^(n+n) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    exact ⟨h.key_bound _ hh,(h.bounded _ (h.inside _ hh).1).trans_le hp,
      (h.bounded _ (h.inside _ hh).2).trans_le hp,
      (h.block_length he).trans_lt (h.length.trans_le hp)⟩

theorem Fits.count (h : Fits n X l) : (aggregate n l).length ≤ X.card^2 := by
  let f := fun e : Arc => (src e,dst e)
  have hn : ((reps n l).map f).Nodup := by
    have he : (reps n l).map (key n) = ((reps n l).map f).map (fun p => p.1*2^n+p.2) := by
      rw [List.map_map]; rfl
    apply List.Nodup.of_map (fun p => p.1*2^n+p.2)
    rw [← he]; exact h.keys
  have hs : ((reps n l).map f).toFinset ⊆ X ×ˢ X := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact mem_product.mpr (h.inside _ (h.sub.subset he))
  have := card_le_card hs
  rw [List.toFinset_card_of_nodup hn,List.length_map,card_product] at this
  rw [aggregate,List.length_map,pow_two]; exact this

theorem Fits.pos (h : Fits n X l) : (Circ.net (aggregate n l)).pos := by
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact Nat.cast_pos.mpr (List.length_pos_of_mem (h.member he))

theorem Fits.closed (h : Fits n X l) : Closed (Circ.net (aggregate n l)) X := by
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact h.inside e (h.sub.subset he)

theorem Fits.tv (h : Fits n X l) (x : Vec ℕ) :
    (Circ.net (aggregate n l)).tv x = Pricing.tv l x := by
  unfold Net.tv norm
  dsimp only [Circ.net]
  rw [List.sum_toFinset _ h.valid.nodup,Pricing.tv,← (h.perm.map _).sum_eq,sum_flatMap,aggregate,
    List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have hu : ((block n l e).map fun f => |diff x f|) =
      (block n l e).map (fun _ => |diff x e|) :=
    List.map_congr_left fun f hf => by rw [diff,(h.ends he hf).1,(h.ends he hf).2]; rfl
  rw [hu]; simp only [List.map_const',List.sum_replicate,nsmul_eq_mul]; rfl

theorem Fits.error (h : Fits n X l) (ht : 0 ≤ t) (x : Vec ℕ) :
    err (Circ.net (aggregate n l)) t x ≤ 2*score l t x := by
  unfold err errors
  change _ ≤ 2*(l.map (fun e => rho t (red x e))).sum
  dsimp only [Circ.net]
  rw [List.sum_toFinset _ h.valid.nodup,← (h.perm.map _).sum_eq,sum_flatMap,aggregate,
    List.map_map,← List.sum_map_mul_left]
  refine List.sum_le_sum fun e he => ?_
  have hh : ((block n l e).map fun f => rho t (red x f)).sum =
      distance ((block n l e).map wt) t (diff x e) := by
    rw [distance,List.map_map]
    apply congrArg List.sum
    exact List.map_congr_left fun f hf => by
      rw [red,diff,(h.ends he hf).1,(h.ends he hf).2]; rfl
  have hu := middle_bound (n := n) (l := (block n l e).map wt)
    (by rw [List.length_map]; exact (h.block_length he).trans h.length.le) ht (diff x e)
  rw [List.length_map] at hu
  rw [hh]; exact hu

end
end WM.Pricing
