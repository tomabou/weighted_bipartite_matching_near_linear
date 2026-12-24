import WeightedMatching.Panel.Graph
namespace WM.Route.Panel
open Cut Trie Finset
variable {x : Settings} {V S : Verts} {E : Edges} {e : Edge} {d : Dart} {v u : ℕ}

theorem inject_entry (he : e.2.1 < 2^bits x) (hf : e.2.2 < 2^bits x) (hv : v < 2^bits x) :
    d ∈ row (inject x e) v ↔ (d.1 = e ∧ tail d = v) ∨ d ∈ row x v := by
  rw [inject_row he hf hv]
  rcases d with ⟨f,b⟩
  by_cases h1 : e.2.1 = v <;> by_cases h2 : e.2.2 = v <;> cases b <;>
    simp [h1,h2,tail] <;> grind

theorem Graph.insert (h : Graph x V E) (hf : Journal.Fit (bits x) (insert e E))
    (ha : e.2.1 ∈ V) (hb : e.2.2 ∈ V) : Graph (inject x e) V (insert e E) := by
  have ht := hf.1 _ (mem_insert_self e E)
  have hv : ∀ d : Dart, d.1 ∈ Insert.insert e E → tail d ∈ V := by
    intro d hd
    rcases mem_insert.mp hd with hh|hh
    · rw [tail,hh]; split <;> assumption
    · exact h.src d hh
  have hm : ∀ v ∈ V, ∀ d ∈ row (inject x e) v,
      (d.1=e ∨ d ∈ row x v) ∧ d.1.1 < 2^bits x ∧ tail d = v := by
    intro v hv d hd
    rcases (inject_entry (h.vertex _ ha) (h.vertex _ hb) (h.vertex v hv)).mp hd with ⟨hh,he⟩|hh
    · exact ⟨.inl hh,hh ▸ ht,he⟩
    · exact ⟨.inr hh,h.address _ hv d hh⟩
  refine ⟨⟨h.pos,h.vertex,hf.1,hf.2,hv,?_,?_⟩,fun v hv d hd => (hm v hv d hd).2⟩
  · intro d hd
    rw [inject_entry (h.vertex _ ha) (h.vertex _ hb) (h.vertex _ (hv _ hd)),
      inject_live ht (hf.1 _ hd)]
    by_cases hh : d.1 = e
    · exact ⟨.inl ⟨hh,rfl⟩,.inl hh⟩
    · obtain ⟨hs,hl⟩ := h.present d ((mem_insert.mp hd).resolve_left hh)
      exact ⟨.inr hs,.inr ⟨fun hc => hh (hf.2 _ hd _ (mem_insert_self _ _) hc),hl⟩⟩
  · intro v hv d hd hl
    obtain ⟨hh,hi,he⟩ := hm v hv d hd
    refine ⟨?_,he⟩
    apply mem_insert.mpr
    rcases hh with hh|hh
    · exact .inl hh
    rcases (inject_live ht hi).mp hl with he|⟨_,hl⟩
    · exact .inl he
    · exact .inr (h.incident _ hv _ hh hl).1

theorem Graph.restrict (h : Graph x V E) (hs : S ⊆ V) (hi : Repair.Intact E S) :
    Graph x S (induced E S) := by
  have hl : induced E S ⊆ E := filter_subset _ _
  refine ⟨⟨h.pos,fun _ hv => h.vertex _ (hs hv),fun _ he => h.edge _ (hl he),
    fun _ he _ hf => h.unique _ (hl he) _ (hl hf),?_,fun _ he => h.present _ (hl he),?_⟩,
    fun _ hv => h.address _ (hs hv)⟩
  · intro d hd; obtain ⟨_,ha,hb⟩ := mem_filter.mp hd
    unfold tail; split <;> assumption
  · intro v hv d hd hh
    obtain ⟨he,ht⟩ := h.incident _ (hs hv) _ hd hh
    refine ⟨mem_filter.mpr ⟨he,?_⟩,ht⟩
    have hs := hi _ he
    have hh : tail d ∈ S := ht ▸ hv
    unfold tail at hh
    split at hh <;> tauto

end WM.Route.Panel
