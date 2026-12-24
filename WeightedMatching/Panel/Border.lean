import WeightedMatching.Panel.Time
namespace WM.Route.Panel
open Machine Machine.Code Cut Repair Trie Finset
noncomputable section

def separates (n : ℕ) (t : Mask) (e : Edge) :=
  if member n t e.2.1 then !member n t e.2.2 else member n t e.2.2
def boundary (s : Scene) (w : List ℕ) :=
  (gather (Repair.graph s) w).filter (separates (width s) (mask (width s) w))
def withdraw (x : Part) (l : List Edge) := l.foldl delete x
def interior (E : Edges) (U : Verts) := E \ border E U

variable {p : Rule} {V U : Verts} {E : Edges} {m : Mass} {g d : ℕ} {e : Edge}
  {x : Part} {s : Scene} {w : List ℕ} {l : List Edge}

theorem separate_ok {n : ℕ} (hw : Fits n w) (ha : e.2.1 < 2^n) (hb : e.2.2 < 2^n) :
    separates n (mask n w) e = across w.toFinset e := by
  have h1 : member n (mask n w) e.2.1 = decide (e.2.1 ∈ w.toFinset) :=
    Bool.eq_iff_iff.mpr (by rw [member_mask hw ha,decide_eq_true_eq,List.mem_toFinset])
  have h2 : member n (mask n w) e.2.2 = decide (e.2.2 ∈ w.toFinset) :=
    Bool.eq_iff_iff.mpr (by rw [member_mask hw hb,decide_eq_true_eq,List.mem_toFinset])
  rw [separates,h1,h2,across]
  cases decide (e.2.1 ∈ w.toFinset) <;> cases decide (e.2.2 ∈ w.toFinset) <;> rfl

theorem Core.boundary (h : Core p V E m s) (hs : w.toFinset ⊆ V) :
    (Panel.boundary s w).Nodup ∧ (Panel.boundary s w).toFinset = border E w.toFinset := by
  obtain ⟨hn,hu,hf⟩ := gathered h.graph.toLayout hs
  have hv : Fits (Repair.width s) w := by
    rw [h.width]; exact fun _ hv => h.table.fit _ (hs (List.mem_toFinset.mpr hv))
  have ht : ∀ e ∈ E, separates (Repair.width s) (mask (Repair.width s) w) e = across w.toFinset e := by
    intro e he
    exact separate_ok hv (h.width.symm ▸ h.table.fit _ (h.graph.ends e he).1)
      (h.width.symm ▸ h.table.fit _ (h.graph.ends e he).2)
  refine ⟨hn.filter _,?_⟩
  ext e
  simp only [Panel.boundary,List.mem_toFinset,List.mem_filter,border,mem_filter]
  constructor
  · rintro ⟨he,ha⟩
    have hx := hu (List.mem_toFinset.mpr he)
    exact ⟨hx,(ht _ hx) ▸ ha⟩
  · rintro ⟨he,ha⟩
    refine ⟨List.mem_toFinset.mp (hf _ he ?_),by rwa [ht _ he]⟩
    by_contra! hn
    simp [across,hn.1,hn.2] at ha

theorem Core.local_size (h : Core p V E m s) (hn : w.Nodup) (hs : w.toFinset ⊆ V) :
    w.length ≤ volume m w.toFinset ∧
    (listRows (Repair.graph s) w).length ≤ volume m w.toFinset ∧
    (gather (Repair.graph s) w).length ≤ volume m w.toFinset := by
  have hl : (listRows (Repair.graph s) w).length ≤ volume m w.toFinset := by
    rw [listRows,flat_length,← List.sum_toFinset _ hn]
    exact sum_le_sum fun v hv => h.rows _ (hs hv)
  refine ⟨?_,hl,?_⟩
  · rw [← List.toFinset_card_of_nodup hn,← volume_unit]
    exact sum_le_sum fun v hv => h.positive _ (hs hv)
  · have he : Bounded (bits (Repair.graph s)) Prod.fst (Cut.extract (Repair.graph s) w) := by
      intro e he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      obtain ⟨ha,ht⟩ := List.mem_filter.mp ha
      obtain ⟨v,hv,hr⟩ := List.mem_flatMap.mp ha
      exact h.graph.edge _ (h.graph.incident _ (hs (List.mem_toFinset.mpr hv)) _ hr ht).1
    apply (unique_sub he).length_le.trans
    rw [Cut.extract,List.length_map]; exact (List.length_filter_le _ _).trans hl

theorem mem_interior : e ∈ interior E U ↔ e ∈ E ∧ (e.2.1 ∈ U ↔ e.2.2 ∈ U) := by
  by_cases h1 : e.2.1 ∈ U <;> by_cases h2 : e.2.2 ∈ U <;> simp [interior,border,across,h1,h2]

theorem intact (hc : Closed V E) (U : Verts) :
    Intact (interior E U) U ∧ Intact (interior E U) (V \ U) := by
  refine ⟨fun _ he => (mem_interior.mp he).2,?_⟩
  intro e he
  obtain ⟨he,hh⟩ := mem_interior.mp he
  simp [mem_sdiff,(hc _ he).1,(hc _ he).2,hh]

theorem internal (E : Edges) (V U : Verts) :
    induced (interior E U) U = induced E U ∧
    induced (interior E U) (V \ U) = induced E (V \ U) := by
  constructor <;> ext e <;> simp only [induced,mem_filter,mem_interior,mem_sdiff] <;> tauto

namespace P
def separates : Code ℝ (fun a : ℕ × Mask × Edge => Panel.separates a.1 a.2.1 a.2.2) :=
  let b := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd.snd)).seq Trie.P.member
  branch ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd.fst)).seq Trie.P.member) (b.unary .negB) b
def boundary : Code ℝ (fun a : Scene × List ℕ => Panel.boundary a.1 a.2) :=
  let n := arg.fst.seq Repair.P.width
  ((n.pair arg.snd).seq Trie.P.mask).extend
    ((((arg.fst.fst.seq graph).pair arg.fst.snd).seq Cut.P.gather).filter
      (((arg.fst.fst.fst.seq Repair.P.width).pair (arg.fst.snd.pair arg.snd)).seq separates))
def withdraw : Code ℝ (fun a : Part × List Edge => Panel.withdraw a.1 a.2) :=
  scan arg.snd arg.fst (arg.snd.seq delete)

theorem separates_time (n : ℕ) (t : Mask) (e : Edge) :
    separates.time (n,t,e) ≤ 302*n+160 := by
  have := Trie.P.member_time n t e.2.1
  have := Trie.P.member_time n t e.2.2
  unfold separates; scalar_time; split <;> omega
theorem boundary_time (h : Core p V E m s) (hn : w.Nodup) (hs : w.toFinset ⊆ V) :
    boundary.time (s,w) ≤ 2100*(bitsOf p+1)*(volume m w.toFinset+1) := by
  obtain ⟨ha,hb,hc⟩ := h.local_size hn hs
  have hm := Trie.P.mask_time (width s) w
  have hh := Cut.P.gather_time (Repair.graph s) w
  rw [h.index] at hh
  have hu := Nat.mul_le_mul_left (bitsOf p+1) (Nat.add_le_add ha hb)
  have := Nat.mul_le_mul_left (bitsOf p+1) ha
  have := Nat.mul_le_mul_left (bitsOf p+1) hc
  have ht : Repair.P.width.time s ≤ 20 := by
    unfold Repair.P.width Repair.P.bitsOf Repair.P.law; scalar_time; omega
  rw [boundary,extend,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (filter_le _ _ _ (302*width s+200) ?_) _) _)
  · unfold graph; scalar_time; rw [h.width] at hm ⊢; ring_nf at *; omega
  · intro e _
    have := separates_time (width s) (mask (width s) w) e
    scalar_time; omega
end P

end
end WM.Route.Panel
