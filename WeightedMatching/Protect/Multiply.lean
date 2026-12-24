import WeightedMatching.Protect.Spec
import WeightedMatching.ListOps

namespace WM.Protect
open Scale Robust Lift Expansion Machine Trie Tree
noncomputable section

def multiplicity (N k : ℕ) (T t : ℝ) (a : Arc ℝ) :=
  copies (Robust.slope (a.2/T) t * t) ((k:ℝ)/N) (N/k+1)

def multiply (N k : ℕ) (T t : ℝ) (E : Arcs) :=
  E.flatMap fun a => List.replicate (multiplicity N k T t a) a.1

def size (N k : ℕ) := N*(N/k+1)
abbrev Schedule := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Job := Schedule × VS × Arcs
abbrev Phase := Job × ℝ × ℝ
abbrev Request := Phase × ℝ

def graph (x : Request) :=
  let j := x.1.1
  multiply j.1.2.2.1 j.1.2.2.2.1 x.1.2.2 x.2 j.2.2

def quoteAt (F : UnitPrice) (x : Request) :=
  let j := x.1.1
  Compress.trim j.1.1 x.1.2.1 j.2.1 (F (j.1.1,j.1.2.1,j.2.1,graph x))

variable {ι : Type} {G : Net ι ℕ} {l : List ι} {vs : VS} {n L N k A C : ℕ}
  {T t θ : ℝ} {F : UnitPrice} {p : Code ℝ F}

def job (G : Net ι ℕ) (l : List ι) (vs : VS) (key : ι → ℕ) (n L N k A : ℕ) : Job :=
  ((n,L,N,k,A),vs,l.map (encode G key))

variable [DecidableEq ι]
theorem multiply_error (key : ι → ℕ) (N k : ℕ) (T t : ℝ)
    (hl : l.Nodup) (he : l.toFinset = G.E) (x : Vec ℕ) (d : ℝ) :
    error (multiply N k T t (l.map (encode G key))) d x =
      err (repeatNet G (mult N k (scaled G T) t)) d x := by
  rw [copied_error,← he,List.sum_toFinset _ hl]
  suffices ∀ r : List ι, error (multiply N k T t (r.map (encode G key))) d x =
    (r.map fun e => (mult N k (scaled G T) t e:ℝ) * rho d (G.res x e)).sum from this l
  intro r
  induction r with
  | nil => rfl
  | cons e r ih =>
    unfold error multiply at *
    rw [List.map_cons,List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_replicate,List.sum_replicate,nsmul_eq_mul,List.map_cons,List.sum_cons]
    rfl

theorem Data.mult_inside (h : Data G l vs n L N k) (key : ι → ℕ) (T t : ℝ) :
    Inside vs (multiply N k T t (l.map (encode G key))) := by
  intro a ha
  obtain ⟨b,hb,ha'⟩ := List.mem_flatMap.mp ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
  rw [(List.mem_replicate.mp ha').2]
  exact h.inside key _ (List.mem_map.mpr ⟨e,he,rfl⟩)

theorem Data.mult_size (h : Data G l vs n L N k) (key : ι → ℕ) (hT : 0 < T) (ht : 0 < t) :
    (multiply N k T t (l.map (encode G key))).length ≤ Protect.size N k := by
  have hh : ∀ s : List ι, s ⊆ l →
      (multiply N k T t (s.map (encode G key))).length ≤ s.length*(N/k+1) := by
    intro s hs
    induction s with
    | nil => simp [multiply]
    | cons a s ih =>
      have hm := (mult_spec h.budget h.small ht (u := scaled G T) (e := a)
        (div_nonneg (h.size.pos _ ((h.edge_iff _).mp (hs List.mem_cons_self))).le hT.le)).1
      rw [multiply,List.map_cons,List.flatMap_cons,List.length_append,List.length_replicate,
        List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih (List.Subset.trans (List.subset_cons_of_subset _ (List.Subset.refl _)) hs)) hm
  exact (hh l (List.Subset.refl _)).trans (Nat.mul_le_mul_right _ (by have := h.cover; omega))

theorem Data.mult_approx (h : Data G l vs n L N k) (key : ι → ℕ)
    (hu : UnitBound p n L A C) (hT : 0 < T) (ht : 0 < t) :
    Common G (scaled G T) A k t
      (price n (F (n,L,vs,multiply N k T t (l.map (encode G key))))) := by
  have hs := h.mult_size key hT ht
  obtain ⟨hh,_⟩ := hu.spec vs _ h.different h.fields (h.mult_inside key T t) (le_trans
    (Nat.add_le_add (show vs.length ≤ N by have := h.cover; omega) hs) h.atMost)
  apply common_approx (u := scaled G T) h.count h.budget h.small ht (fun _ he => div_nonneg
    (h.size.pos _ he).le hT.le) (by positivity)
  intro y d hd
  rw [← multiply_error key N k T t h.nodup h.all,← multiply_error key N k T t h.nodup h.all]
  exact hh y d hd

theorem Data.quoted (h : Data G l vs n L N k) (key : ι → ℕ)
    (hu : UnitBound p n L A C) (hT : 0 < T) (ht : 0 < t) (hp : 0 ≤ θ)
    (he : ∀ e ∈ G.E, |G.c e| ≤ θ) :
    let f := price n (quoteAt F ((job G l vs key n L N k A,θ,T),t))
    Common G (scaled G T) A k t f ∧ ∀ v ∈ vs.toFinset, |f v| ≤ (2^L:ℝ)^2 * θ := by
  let z := F (n,L,vs,multiply N k T t (l.map (encode G key)))
  refine ⟨Compress.common hp h.fields h.field_len h.ends he
    (fun _ hx => div_nonneg (h.size.pos _ hx).le hT.le) ht (h.mult_approx key hu hT ht),?_⟩
  intro v hv
  obtain ⟨h₁,h₂⟩ := (Compress.spec hp h.fields h.field_len z).1 v (List.mem_toFinset.mp hv)
  change |price n (Compress.trim n θ vs z) v| ≤ _
  rw [abs_of_nonneg h₁]
  exact h₂.trans (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
    (show vs.length ≤ N by have := h.cover; omega)).trans h.max₁) hp)

end
end WM.Protect
