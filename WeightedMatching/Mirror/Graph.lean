import WeightedMatching.Mirror.Layout

/-! The two sides both use the dense numbering of active vertices.
An original edge and its reverse have the same negated weight. An
unmatched active vertex can be covered at zero cost by a diagonal. -/
namespace WM.Mirror
variable {W : Type} [AddCommGroup W]

def forward (a : Index) (e : Edge W) : Edge W :=
  (4*number e, L a e, R a e, 0-wt e)

def reverse (a : Index) (e : Edge W) : Edge W :=
  (4*number e+1, R a e, L a e, 0-wt e)

def diag (i : ℕ) : Edge W := (4*i+2,i,i,0)

def edges (a : Index) (E : Edges W) : Edges W :=
  E.map (forward a) ++ E.map (reverse a) ++ (List.range a.1).map diag

def make (a : Index) (E : Edges W) : Input W := ((a.1,a.1),edges a E)

variable {G : Instance W} {a : Index} {e : Edge W} {i : ℕ} {E : Edges W}

theorem edges_mem : e ∈ edges a E ↔
    (∃ f ∈ E, forward a f = e) ∨ (∃ f ∈ E, reverse a f = e) ∨ (∃ i < a.1, diag i = e) := by
  simp only [edges,List.mem_append,List.mem_map,List.mem_range,or_assoc]

theorem edges_length (a : Index) (E : Edges W) : (edges a E).length = 2*E.length+a.1 := by
  simp [edges,two_mul,add_assoc]

theorem numbered (a : Index) (G : Instance W) : ((edges a G.edges).map number).Nodup := by
  simp only [edges,List.map_append,List.map_map]
  have h₁ : (G.edges.map (number ∘ forward a)).Nodup := by
    refine G.nodup.map_on ?_
    intro e he f hf heq
    change 4*number e = 4*number f at heq
    exact List.inj_on_of_nodup_map G.numbered he hf (by omega)
  have h₂ : (G.edges.map (number ∘ reverse a)).Nodup := by
    refine G.nodup.map_on ?_
    intro e he f hf heq
    change 4*number e+1 = 4*number f+1 at heq
    exact List.inj_on_of_nodup_map G.numbered he hf (by omega)
  have h₃ : ((List.range a.1).map (number ∘ diag (W := W))).Nodup := by
    apply List.nodup_range.map_on
    intro i _ j _ hij
    change 4*i+2 = 4*j+2 at hij
    omega
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h₁,h₂,?_⟩,h₃,?_⟩
  · intro x hx y hy
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hy
    change 4*number e ≠ 4*number f+1
    omega
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with he | he
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp he
      change 4*number e ≠ 4*i+2
      omega
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp he
      change 4*number e+1 ≠ 4*i+2
      omega

def Layout.graph (h : Layout G a) : Instance W where
  l := a.1
  r := a.1
  edges := edges a G.edges
  numbered := numbered a G
  bounds e he := by
    rcases edges_mem.mp he with ⟨f,hf,rfl⟩|⟨f,hf,rfl⟩|⟨i,hi,rfl⟩
    · exact ⟨h.smallL _ hf,h.smallR _ hf⟩
    · exact ⟨h.smallR _ hf,h.smallL _ hf⟩
    · exact ⟨hi,hi⟩

theorem Layout.graph_size (h : Layout G a) : h.graph.m ≤ 4*G.m := by
  change (edges a G.edges).length ≤ _
  rw [edges_length]
  change 2*G.m + a.1 ≤ _
  have := h.size
  omega

theorem Layout.graph_vertices (h : Layout G a) : h.graph.n ≤ 2*G.n := by
  change a.1+a.1 ≤ _
  have := h.bound
  omega

end WM.Mirror
