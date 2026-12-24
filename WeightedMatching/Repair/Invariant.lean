import WeightedMatching.Transfer.Theorem

/-! Witness at one repair level. A missing unit is charged only
on the side of a cut that contains its vertex. -/
namespace WM.Route.Repair
open Cut Finset
abbrev Walks := List Shipment

def degree (l : Walks) (v : ℕ) := freq (Transfer.ends l) v
def boundary (l : Walks) (S : Verts) := Game.cost (Game.realized l) S
def Located (V : Verts) (l : Walks) := Within V (Transfer.ends l)
def Light (γ : Mass) (V S : Verts) := volume γ S ≤ volume γ (V \ S)

structure Certificate (V : Verts) (E : Edges) (m γ : Mass)
    (b k c : ℕ) (r : Mass) (l : Walks) : Prop where
  inside : Located V l
  paths : Routes E l c
  bound : ∀ v ∈ V, degree l v + r v ≤ b*m v
  cut : ∀ S ⊆ V, Light γ V S → volume m S ≤ k*(boundary l S + volume r S)

variable {V U S : Verts} {E F : Edges} {m γ r : Mass}
  {b k c : ℕ} {l y z : Walks} {d : Transfer.Plan} {v : ℕ} {s : Shipment}

theorem degree_append (l y : Walks) (v : ℕ) :
    degree (l++y) v = degree l v + degree y v := by
  rw [degree,freq_perm (Transfer.ends_perm _ _),freq_append]; rfl

theorem degree_perm (h : l.Perm y) (v : ℕ) : degree l v = degree y v :=
  congrFun (freq_perm ((h.map startOf).append (h.map endOf))) v

theorem boundary_append (l y : Walks) (S : Verts) :
    boundary (l++y) S = boundary l S + boundary y S := by
  rw [boundary,Game.realized,List.map_append,Game.cost_append]; rfl

theorem boundary_perm (h : l.Perm y) (S : Verts) : boundary l S = boundary y S :=
  Game.cost_perm (h.map _) _

theorem boundary_le (l : Walks) (S : Verts) : boundary l S ≤ volume (degree l) S := by
  have hh := Game.ghost_cost ((l.map fun s => (startOf s).1,l.map fun s => (endOf s).1),[]) S
  change _ ≤ volume (freq (Transfer.ends l)) S
  rw [Transfer.freq_hits,Transfer.ends,List.map_append,List.map_map,List.map_map]
  have he : Game.realized l =
      (l.map fun s => (startOf s).1).zip (l.map fun s => (endOf s).1) := by
    clear hh
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,List.map_cons,List.zip_cons_cons,← ih]; rfl
  rw [boundary,he]; exact hh

theorem Located.ends (h : Located V l) (hs : s ∈ l) :
    (startOf s).1 ∈ V ∧ (endOf s).1 ∈ V :=
  ⟨h _ (List.mem_append_left _ (List.mem_map_of_mem hs)),
    h _ (List.mem_append_right _ (List.mem_map_of_mem hs))⟩

theorem located (h : ∀ s ∈ l, (startOf s).1 ∈ V ∧ (endOf s).1 ∈ V) : Located V l := by
  intro a ha
  rcases List.mem_append.mp ha with hv|hv
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv; exact (h _ hs).1
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv; exact (h _ hs).2

theorem Located.sub (h : Located V l) (hs : y ⊆ l) : Located V y :=
  located fun _ hy => h.ends (hs hy)
theorem Located.append (h : Located V l) (hy : Located V y) : Located V (l++y) :=
  located fun _ hs => (List.mem_append.mp hs).elim (fun ha => h.ends ha) (fun ha => hy.ends ha)

theorem blank (V : Verts) (E : Edges) (m γ : Mass) (hb : 1 ≤ b) (hk : 1 ≤ k) (c : ℕ) :
    Certificate V E m γ b k c m [] := by
  refine ⟨by simp [Located,Within,Transfer.ends],⟨by simp,by simp [joined,crossing]⟩,?_,?_⟩
  · intro v _
    simpa [degree,Transfer.ends,freq,Trie.segment] using Nat.le_mul_of_pos_left (m v) hb
  · intro S _ _
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hk)

theorem Certificate.stable (h : Certificate V E m γ b k c r l)
    (hc : Closed V E) (hr : volume r V = 0) : Expands V E m (k*c) := by
  have hh : ∀ A ⊆ V, Light γ V A → volume m A ≤ k*c*Cut.cut E A := by
    intro A ha hl
    have ht := h.cut A ha hl
    rw [show volume r A = 0 from Nat.eq_zero_of_le_zero ((volume_mono r ha).trans hr.le),
      add_zero] at ht
    rw [mul_assoc]
    exact ht.trans (Nat.mul_le_mul_left _ (Game.embedded h.paths _))
  intro S hs
  by_cases he : Light γ V S
  · exact (min_le_left _ _).trans (hh _ hs he)
  · have hu : Light γ V (V \ S) := by
      rw [Light,sdiff_sdiff_eq_self hs]; exact (lt_of_not_ge he).le
    have ht := hh (V \ S) sdiff_subset hu
    rw [cut_compl hc] at ht
    exact (min_le_right _ _).trans ht

theorem Certificate.weaken (h : Certificate V E m γ b k c r l)
    {b' k' c' : ℕ} (hb : b ≤ b') (hk : k ≤ k') (hc : c ≤ c') :
    Certificate V E m γ b' k' c' r l :=
  ⟨h.inside,⟨h.paths.walk,fun e => (h.paths.load e).trans hc⟩,
    fun _ hv => (h.bound _ hv).trans (Nat.mul_le_mul_right _ hb),
    fun _ hs hl => (h.cut _ hs hl).trans (Nat.mul_le_mul_right _ hk)⟩

end WM.Route.Repair
