import WeightedMatching.Route.Log
import WeightedMatching.ListOps

/-! Enumerating the oriented units of net flow by scanning the log.
No enumeration of the whole graph is required. -/
namespace WM.Route
open Machine Trie

def touched (n : ℕ) (l : List Shipment) := unique n Prod.fst (channels l)
def copies (x : Settings) (f : Flow) (e : Edge) :=
  let c := capacity x
  let j := units x f e
  if decide (j ≤ c) then List.replicate (c-j) (e,false) else List.replicate (j-c) (e,true)
def enumerate (x : Settings) (f : Flow) (l : List Shipment) :=
  (touched (bits x) l).flatMap (copies x f)

variable {x : Settings} {V : Verts} {E : Edges} {r : Rows} {f : Flow}
  {i v : ℕ} {a d : Dart} {e : Edge} {p : Path} {l : List Shipment}

theorem copies_length (x : Settings) (f : Flow) (e : Edge) :
    (copies x f e).length = (net x f e).natAbs := by
  unfold copies net
  simp only [decide_eq_true_eq]
  split <;> rw [List.length_replicate] <;> omega

theorem mem_copies (h : d ∈ copies x f e) : d.1 = e := by
  simp only [copies,decide_eq_true_eq] at h
  split at h <;> rw [(List.mem_replicate.mp h).2]

theorem copies_sum (x : Settings) (f : Flow) (w : Edge → ℤ) (e : Edge) :
    pathSum w (copies x f e) = net x f e * w e := by
  simp only [copies,decide_eq_true_eq,pathSum,net]
  split <;> simp only [List.map_replicate,List.sum_replicate,nsmul_eq_mul,gain,Bool.false_eq_true,if_false,if_true]
  · rw [Nat.cast_sub (by assumption)]; ring
  · rw [Nat.cast_sub (by omega)]

theorem flat_length {A B : Type} (l : List A) (f : A → List B) :
    (l.flatMap f).length = (l.map fun a => (f a).length).sum := by
  induction l <;> simp [*]

theorem flat_sum (w : Edge → ℤ) (l : List Edge) (f : Edge → Path) :
    pathSum w (l.flatMap f) = (l.map fun e => pathSum w (f e)).sum := by
  unfold pathSum; induction l <;> simp_all

theorem flat_load (x : Settings) (f : Flow) (l : List Edge) (h : l.Nodup) (e : Edge) :
    crossing (l.flatMap (copies x f)) e = if e ∈ l then (net x f e).natAbs else 0 := by
  induction l with
  | nil => simp [crossing]
  | cons a l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,crossing_append,ih hl]
    by_cases he : e = a
    · subst a
      have hh : (copies x f e).filter (fun d => decide (d.1 = e)) = copies x f e :=
        List.filter_eq_self.mpr fun _ hd => decide_eq_true (mem_copies hd)
      rw [crossing,hh,copies_length,if_neg hn,if_pos List.mem_cons_self,add_zero]
    · have hh : (copies x f a).filter (fun d => decide (d.1 = e)) = [] :=
        List.filter_eq_nil_iff.mpr fun _ hd => by simp [mem_copies hd,Ne.symm he]
      rw [crossing,hh,List.length_nil,zero_add]
      simp [he]

variable (g : Layout x V E)
include g

theorem LogOf.touched (h : LogOf x V E f l) :
    let r := Route.touched (bits x) l
    r.Nodup ∧ r.toFinset ⊆ E ∧ ∀ e ∈ E, e ∉ r.toFinset → net x f e = 0 := by
  have hb : Bounded (bits x) Prod.fst (channels l) := fun _ he => g.edge _ (h.inside _ he)
  have hk : Keyed Prod.fst (channels l) :=
    fun _ ha _ he => g.unique _ (h.inside _ ha) _ (h.inside _ he)
  refine ⟨Trie.nodup hb,fun e he => h.inside e ((mem_unique hb hk e).mp (List.mem_toFinset.mp he)),?_⟩
  intro e he hn
  have hh := h.zero g he (fun hm => hn (List.mem_toFinset.mpr ((mem_unique hb hk e).mpr hm)))
  simp [net,hh]

theorem LogOf.enum_inside (h : LogOf x V E f l) :
    ∀ d ∈ enumerate x f l, d.1 ∈ E := by
  intro d hd
  obtain ⟨e,he,hh⟩ := List.mem_flatMap.mp hd
  rw [mem_copies hh]
  exact (h.touched g).2.1 (List.mem_toFinset.mpr he)

theorem LogOf.enum_test (h : LogOf x V E f l) (w : Edge → ℤ) :
    pathSum w (enumerate x f l) = test x E f w := by
  obtain ⟨hn,hs,hz⟩ := h.touched g
  rw [enumerate,flat_sum,test,← Finset.sum_subset hs (by intro e he hm; rw [hz e he hm,zero_mul]),
    List.sum_toFinset _ hn]
  simp only [copies_sum]

theorem LogOf.enum_load (h : LogOf x V E f l) (hv : Valid x V E r f) :
    ∀ e, crossing (enumerate x f l) e ≤ capacity x := by
  intro e
  rw [enumerate,flat_load _ _ _ (h.touched g).1]
  split
  · next hm =>
    have := hv.net_le ((h.touched g).2.1 (List.mem_toFinset.mpr hm))
    rw [abs_le] at this; omega
  · exact Nat.zero_le _

theorem LogOf.enum_length (h : LogOf x V E f l) :
    (enumerate x f l).length ≤ height x*l.length := by
  obtain ⟨hn,hs,_⟩ := h.touched g
  rw [enumerate,flat_length]
  simp only [copies_length]
  rw [← List.sum_toFinset _ hn]
  exact (Finset.sum_le_sum_of_subset hs).trans ((h.magnitude g).trans h.size)

end WM.Route
