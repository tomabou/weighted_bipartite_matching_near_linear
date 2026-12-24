import WeightedMatching.Flow.Changes
namespace WM.Flow
open Scale Finset Node
open Atlas (Chart chart)
open Canopy (Stack Ladder)
open Track (Scene)
noncomputable section
variable {C K : Chart} {x y : Stack} {l : Notify.Log} {u : ℕ} {r : Changes}

theorem change_eq (h : Revision C K x y l) (hu : u ∈ C.nodes) :
    change C.n C.h x y u=replace u (row C u) (row K u) := by
  rw [change,h.old.read _ hu,h.at_new hu]; rfl

theorem permitted (h : Revision C K x y l) :
    legal (Atlas.next C.n) (changes C.n C.h x y l.2.1) := by
  intro a ha
  obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp ha
  have hc : u ∈ C.nodes := h.frame.valid.rows u hu
  have hk : u ∈ K.nodes := h.nodes.symm ▸ hc
  rw [change_eq h hc] at ha
  exact replace_legal (a:=row C u) (b:=row K u) (h.short hc) ((h.old.bound u hc).trans_lt h.room)
    ((h.new.bound u hk).trans_lt (h.top.trans_lt h.room)) a ha

theorem sum_flat (q : Vec ℕ) (l : List ℕ) (f : ℕ → Changes) :
    effect q (l.flatMap f)=(l.map fun u => effect q (f u)).sum := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [List.flatMap_cons,effect_append,ih,List.map_cons,List.sum_cons]

theorem difference (h : Revision C K x y l) (q : Vec ℕ) :
    effect q (changes C.n C.h x y l.2.1)=
      (∑ u ∈ K.nodes, term q u (row K u)) - ∑ u ∈ C.nodes, term q u (row C u) := by
  rw [changes,sum_flat,← List.sum_toFinset _ h.frame.valid.rowsUnique,h.nodes,← sum_sub_distrib]
  have hs : l.2.1.toFinset ⊆ C.nodes := fun _ hm => h.frame.valid.rows _ (List.mem_toFinset.mp hm)
  refine Eq.trans (sum_congr rfl fun u hu => ?_) (sum_subset hs (fun u hu hn => ?_))
  · exact (congrArg (effect q) (change_eq h (hs hu))).trans (replace_effect q u _ _)
  · rw [row,row,h.stable hu (mt List.mem_toFinset.mpr hn),sub_self]

theorem moved (h : Revision C K x y l) (hb : Baseline C K r) :
    Moved C K (r++changes C.n C.h x y l.2.1) := by
  refine ⟨legal_append.mpr ⟨hb.1,permitted h⟩,fun q => ?_⟩
  rw [expression,expression,hb.2,effect_append,difference h]; ring

theorem unchanged (h : Revision C K x y l) (hx : K.B.X=C.B.X) (hg : K.a.g=C.a.g) :
    Baseline C K [] := by
  simp only [Baseline,legal,List.not_mem_nil,IsEmpty.forall_iff,implies_true,true_and]
  intro q; rw [h.n,hx,hg,h.top]; simp [effect]

theorem raised (h : Revision C K x y l) (hx : K.B.X=C.B.X) (hf : Route.Tally.Fit C.n C.B.X)
    {v : ℕ} {d : ℝ} (hg : K.a.g=Save.addGain C.n C.a.g v d) (hv : v<2^C.n) :
    Baseline C K [(if v ∈ C.B.X then C.top else v,d)] := by
  refine ⟨?_,fun q => ?_⟩
  · simp only [legal,List.mem_singleton,forall_eq]
    split
    · exact h.room
    · exact hv.trans_le (Atlas.next_ge _)
  rw [h.n,hx,hg,h.top,base_add hf hv]; simp [effect]

end
end WM.Flow
