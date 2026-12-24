import WeightedMatching.Tree.Winner

/-! Both oracle bounds for a single run of the forest kernel. -/
namespace WM.Tree
open Scale
noncomputable section

variable {ι : Type} [DecidableEq ι] {l : List ι} {A : Encoding ι} {g : Charges ℝ}

structure Guarantee (A : Encoding ι) (E : Finset ι) (g : Charges ℝ) (k : ℝ)
    (out : KernelOut ℝ) : Prop where
  res : norm E A.w (fun e => A.c e - A.ends.B (K.val out.1) e) = out.2.1
  price : ∀ z, out.2.1 ≤ k * norm E A.w (fun e => A.c e - A.ends.B z e)
  pos : 0 < out.2.2.2.2
  nonneg : 0 ≤ out.2.2.2.1
  numerator : charge g (K.val out.2.2.1) = out.2.2.2.1
  tv : norm E A.w (A.ends.B (K.val out.2.2.1)) ≤ out.2.2.2.2
  cut : ∀ z, out.2.2.2.2 * |charge g z| ≤ k * out.2.2.2.1 * norm E A.w (A.ends.B z)

theorem sorted_guarantee (ho : Order l A.w) (hu : A.UniqueKeys l)
    (hp : ∀ e ∈ l, 0 < A.w e) (hr : Represented A.ends l.toFinset (charge g)) :
    Guarantee A l.toFinset g l.length (K.sortedKernel (A.input l g)) := by
  have hi := keys_include A l g
  let t := K.build (l.map A.arc) (K.keys (A.input l g)) none
  have he : norm l.toFinset A.w (fun e => A.c e - A.ends.B (K.val t) e)
      = K.measure (l.map A.arc) t true := (measure_eq A ho.unique t true).symm
  obtain ⟨hc,hpos,_⟩ := choice_spec A ho.unique g
  refine ⟨he,?_,hpos,hc.nonneg,hc.gain,hc.mass,?_⟩
  · intro z
    apply le_trans _ (price_bound A.ends ho A.c z)
    apply le_of_eq
    apply he.symm.trans
    rw [show t = _ from price_store hi]
    exact Finset.sum_congr rfl (fun _ he' => by simp only [val_store_B hi _ _ (List.mem_toFinset.mp he')])
  · exact cut_bound ho hr hpos.le hc.nonneg (choice_best ho.unique hu hr hp)

theorem solve_guarantee (hn : l.Nodup) (hu : A.UniqueKeys l)
    (hp : ∀ e ∈ l, 0 < A.w e) (hr : Represented A.ends l.toFinset (charge g)) :
    Guarantee A l.toFinset g l.length (K.solve (A.input l g)) := by
  let r := fun e f => A.w f ≤ A.w e
  let ls := l.insertionSort r
  have hperm : ls.Perm l := List.perm_insertionSort r l
  have hsort : K.sort (l.map A.arc) = ls.map A.arc :=
    (List.map_insertionSort r (fun a b : Arc ℝ => b.2 ≤ a.2) A.arc l
      (fun _ _ _ _ => Iff.rfl)).symm
  have he := List.toFinset_eq_of_perm _ _ hperm
  have hp' : ∀ e ∈ ls, 0 < A.w e := fun e hv => hp e (hperm.mem_iff.mp hv)
  have hu' : A.UniqueKeys ls :=
    fun e hv f hf => hu e (hperm.mem_iff.mp hv) f (hperm.mem_iff.mp hf)
  have ho : Order ls A.w := by
    letI : IsTotal ι r := ⟨fun i j => le_total (A.w j) (A.w i)⟩
    letI : IsTrans ι r := ⟨fun _ _ _ h k => le_trans k h⟩
    exact ⟨hn.perm hperm.symm, List.sorted_insertionSort r l, fun _ h => (hp' _ h).le⟩
  have hb := sorted_guarantee ho hu' hp' (g := g) (by rwa [he])
  rw [he,hperm.length_eq] at hb
  simp only [K.solve,Encoding.input,hsort]
  exact hb

end
end WM.Tree
