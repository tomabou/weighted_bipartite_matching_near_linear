import WeightedMatching.Panel.State
namespace WM.Route.Panel
open Cut Repair Tally Trie Finset

def extra (p : Rule) (g d : ℕ) := bank p g d*2^(d+1)
def lostFee (p : Rule) (g d : ℕ) := extra p g d*(2*loadAt p d)

variable {p : Rule} {V U : Verts} {E : Edges} {m m' : Mass} {v i j d g : ℕ}
  {x : Part} {e : Edge} {s : Scene}

theorem Valid.spawn (h : Valid p d V E m x) (hp : Rules p g d)
    (hv : v < 2^bitsOf p) (hn : v ∉ V) :
    Valid p d (insert v V) E (addOne m v) (Panel.spawn x v) ∧
    balance p g d (Panel.spawn x v) ≤ balance p g d x + extra p g d := by
  obtain ⟨h,ha⟩ := h
  have hf : Fit (bitsOf p) (insert v V) := by
    intro u hu; exact (mem_insert.mp hu).elim (fun he => he ▸ hv) (h.table.fit _)
  have hm : ∀ u ∈ insert v V, addOne m v u = growMass V m v 1 u := by
    intro u hu
    by_cases he : u = v
    · simp [addOne,growMass,combined,trim,he,hn]
    · simp [addOne,growMass,combined,trim,he,(mem_insert.mp hu).resolve_left he]
  have ins := mem_insert_self v V
  obtain ⟨ho,hb⟩ := ha.raise hp (subset_insert v V) hf ins 1
  obtain ⟨hg,he,ht⟩ := h.graph.create (h.index.symm ▸ hv) hn
  have hw := fun {u} => h.write (u := u) hv 1 1 [0] rfl
  refine ⟨⟨⟨h.law,?_,hg,h.setup,?_,?_,fun _ hu => (hw hu).1,fun _ hu => (hw hu).2⟩,?_⟩,?_⟩
  · change Rep _ (bump (width x.1) x.1.2 v 1) _ _
    rw [h.width]; exact (((h.table.larger (subset_insert _ _) hf).bump ins 1).ext hm)
  · intro u hu; rcases mem_insert.mp hu with rfl|hu
    · simp [addOne]
    simp [addOne,show u ≠ v by rintro rfl; contradiction,h.positive _ hu]
  · intro u hu
    change (row (create (graph x.1) v) u).length ≤ _
    rcases mem_insert.mp hu with rfl|hu
    · rw [he]; exact Nat.zero_le _
    rw [ht _ hu,addOne,if_neg (by rintro rfl; contradiction)]; exact h.rows u hu
  · change Sound _ _ _ _ _ (Repair.raise (width x.1) x.2 v 1)
    rw [h.width]; exact ho.ext hm
  · unfold balance pay extra Panel.spawn; dsimp only; rw [h.width]
    have := Nat.mul_le_mul_left (bank p g d) hb
    rw [mul_add,mul_one] at this; exact this

theorem Valid.grow (h : Valid p d V E m x) (hp : Rules p g d)
    (hv : v ∈ V) (i : ℕ) :
    Valid p d V E (increase m v i) (Panel.grow x v i) ∧
    balance p g d (Panel.grow x v i) ≤ balance p g d x + extra p g d*i := by
  obtain ⟨h,ha⟩ := h
  have hm : ∀ u ∈ V, increase m v i u = growMass V m v i u := by
    intro u hu; simp [increase,growMass,combined,trim,hu]
  obtain ⟨ho,hb⟩ := ha.raise hp Subset.rfl h.table.fit hv i
  have hl : (List.replicate i 0 ++ slots (graph x.1) (reserve x.1) v).length =
      val (width x.1) x.1.2 v+i := by
    rw [List.length_append,List.length_replicate,h.width,h.table.get hv,add_comm]
    exact congrArg (·+i) (h.slots v hv)
  have hx := fun {u} => h.write (u := u) (h.table.fit v hv) i _ _ hl
  have he : ∀ u, increase m v i u = if u=v then val (width x.1) x.1.2 v+i else m u := by
    intro u; rw [h.width,h.table.get hv]; by_cases hn : u=v <;> simp [increase,hn]
  refine ⟨⟨⟨h.law,?_,h.graph,h.setup,?_,?_,?_,?_⟩,?_⟩,?_⟩
  · change Rep _ (bump (width x.1) x.1.2 v i) _ _
    rw [h.width]; exact h.table.bump hv _
  · intro u hu; exact (h.positive _ hu).trans_le (Nat.le_add_right _ _)
  · intro u hu; exact (h.rows _ hu).trans (Nat.le_add_right _ _)
  · intro u hu; rw [he]; exact (hx (mem_insert_of_mem hu)).1
  · intro u hu; rw [he]; exact (hx (mem_insert_of_mem hu)).2
  · change Sound _ _ _ _ _ (Repair.raise (width x.1) x.2 v i)
    rw [h.width]; exact ho.ext hm
  · unfold balance pay extra Panel.grow; dsimp only; rw [h.width]
    have := Nat.mul_le_mul_left (bank p g d) hb
    rw [mul_add,← mul_assoc] at this; exact this

theorem Valid.delete (h : Valid p d V E m x) (hp : Rules p g d) (he : e ∈ E) :
    Valid p d V (E.erase e) m (Panel.delete x e) ∧
    balance p g d (Panel.delete x e) ≤ balance p g d x + lostFee p g d := by
  obtain ⟨h,ha⟩ := h
  obtain ⟨ho,hb⟩ := ha.erase hp he
  refine ⟨⟨⟨h.law,h.table,h.graph.remove he,h.setup,h.positive,h.rows,h.measure,h.slots⟩,?_⟩,?_⟩
  · change Sound _ _ _ _ _ (removeEdge (width x.1) x.2 e)
    rw [h.width]; exact ho
  · unfold balance pay lostFee extra Panel.delete; dsimp only; rw [h.width]
    have := Nat.mul_le_mul_left (bank p g d) hb
    rw [mul_add,← mul_assoc] at this; exact this

theorem Valid.link (h : Valid p d V E m x) (hp : Rules p g d)
    (hv : e.2.1 ∈ V) (hu : e.2.2 ∈ V) (he : e ∉ E) (hf : Journal.Fit (bitsOf p) (insert e E)) :
    Valid p d V (insert e E) (endpoints m e) (Panel.link x e) ∧
    balance p g d (Panel.link x e) ≤ balance p g d x + 2*extra p g d := by
  obtain ⟨hh,h1⟩ := h.grow hp hv 1
  obtain ⟨⟨hc,ha⟩,h2⟩ := hh.grow hp hu 1
  let y := Panel.grow (Panel.grow x e.2.1 1) e.2.2 1
  change Core p V E (endpoints m e) y.1 at hc
  have hi := hc.graph.insert (hc.index.symm ▸ hf) hv hu
  obtain ⟨hs,ht⟩ := ha.insert hf he
  refine ⟨⟨⟨hc.law,hc.table,hi,hc.setup,hc.positive,?_,hc.measure,hc.slots⟩,?_⟩,?_⟩
  · intro u hm
    change (row (inject (graph y.1) e) u).length ≤ _
    rw [inject_row (hc.graph.vertex _ hv) (hc.graph.vertex _ hu) (hc.graph.vertex _ hm)]
    have := h.1.rows _ hm
    change (row (graph x.1) u).length ≤ _ at this
    rw [List.length_append,List.length_append]
    change _ + (row (graph x.1) u).length ≤ _
    by_cases h1 : e.2.1 = u <;> by_cases h2 : e.2.2 = u <;>
      simp only [h1,h2,eq_comm (a := u),ite_true,ite_false,List.length_nil,List.length_cons,
        endpoints,increase] <;> omega
  · change Sound _ _ _ _ _ (insertEdge (width y.1) y.2 e)
    rw [hc.width]; exact hs
  · have hx : balance p g d (connect y e) ≤ balance p g d y := by
      unfold balance pay connect; dsimp only; rw [hc.width]; exact Nat.mul_le_mul_left _ ht
    apply hx.trans; unfold y; omega

end WM.Route.Panel
