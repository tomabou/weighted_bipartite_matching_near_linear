import WeightedMatching.Mirror.Lift

namespace WM.Mirror
open Machine

variable {W : Type}

abbrev Originals (W : Type) := Buffer (Edge W)

def store (s : Originals W) (e : Edge W) := put s (number e) e
def originals (E : Edges W) (s : Originals W) := E.foldl store s

def Saved (G : Instance W) (s : Originals W) : Prop := ∀ e ∈ G.edges, s (number e) = e

def tag (e : Edge W) := number e - 4*(number e/4)
def original (s : Originals W) (e : Edge W) := s (number e/4)
def select (k : ℕ) (e : Edge W) := decide (tag e = k)
def project (k : ℕ) (s : Originals W) (X : Edges W) :=
  (X.filter (select k)).map (original s)

variable {G : Instance W} {E X : Edges W} {s : Originals W} {a : Index} {e : Edge W}

theorem stored (G : Instance W) (s : Originals W) : Saved G (originals G.edges s) := by
  intro e he
  suffices ∀ E : Edges W, E ⊆ G.edges → e ∈ E → originals E s (number e) = e from
    this G.edges (List.Subset.refl _) he
  intro E hE hm
  induction E using List.reverseRecOn with
  | nil => contradiction
  | append_singleton E f ih =>
    rw [originals,List.foldl_append,List.foldl_cons,List.foldl_nil,store]
    by_cases h : number e = number f
    · have heq := List.inj_on_of_nodup_map G.numbered he (hE (by simp : f ∈ E++[f])) h
      rw [h,get_put,heq]
    · have hx : e ∈ E :=
        (List.mem_append.mp hm).resolve_right (fun hn => h (congrArg number (List.mem_singleton.mp hn)))
      rw [get_ne h]
      exact ih (fun _ h => hE (List.mem_append_left _ h)) hx

variable [AddCommGroup W]

@[simp] theorem tag_fwd (a : Index) (e : Edge W) : tag (forward a e) = 0 := by
  change 4*number e - 4*(4*number e/4) = 0
  omega

@[simp] theorem tag_rev (a : Index) (e : Edge W) : tag (reverse a e) = 1 := by
  change 4*number e+1 - 4*((4*number e+1)/4) = 1
  omega

@[simp] theorem tag_diag (i : ℕ) : tag (diag (W := W) i) = 2 := by
  change 4*i+2 - 4*((4*i+2)/4) = 2
  omega

theorem Saved.fwd (h : Saved G s) (a : Index) (he : e ∈ G.edges) :
    original s (forward a e) = e := by
  change s (4*number e/4) = e
  rw [show 4*number e/4 = number e by omega,h e he]

theorem Saved.rev (h : Saved G s) (a : Index) (he : e ∈ G.edges) :
    original s (reverse a e) = e := by
  change s ((4*number e+1)/4) = e
  rw [show (4*number e+1)/4 = number e by omega,h e he]

theorem forward_of_select (h : Saved G s) (he : e ∈ edges a G.edges) (ht : select 0 e) :
    original s e ∈ G.edges ∧ forward a (original s e) = e := by
  rcases edges_mem.mp he with ⟨f,hf,rfl⟩|⟨f,hf,rfl⟩|⟨i,_,rfl⟩
  · rw [h.fwd _ hf]; exact ⟨hf,rfl⟩
  · simp [select] at ht
  · simp [select] at ht

theorem reverse_of_select (h : Saved G s) (he : e ∈ edges a G.edges) (ht : select 1 e) :
    original s e ∈ G.edges ∧ reverse a (original s e) = e := by
  rcases edges_mem.mp he with ⟨f,hf,rfl⟩|⟨f,hf,rfl⟩|⟨i,_,rfl⟩
  · simp [select] at ht
  · rw [h.rev _ hf]; exact ⟨hf,rfl⟩
  · simp [select] at ht

theorem projections (h : Saved G s) (hx : Matching (edges a G.edges) X) :
    Matching G.edges (project 0 s X) ∧ Matching G.edges (project 1 s X) := by
  have hu (e : Edge W) (he : e ∈ X.filter (select 0)) :=
    forward_of_select h (hx.sub (List.mem_filter.mp he).1) (List.mem_filter.mp he).2
  have hv (e : Edge W) (he : e ∈ X.filter (select 1)) :=
    reverse_of_select h (hx.sub (List.mem_filter.mp he).1) (List.mem_filter.mp he).2
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro e he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      exact (hu _ hx).1
    · rw [project,List.map_map]
      apply (hx.filter _).nodup.map_on
      intro e he f hf hh
      apply (hx.filter _).src_unique he hf
      rw [← (hu _ he).2,← (hu _ hf).2]
      exact congrArg (fun i => rank a.2 (Direct.left i)) hh
    · rw [project,List.map_map]
      apply (hx.filter _).nodup.map_on
      intro e he f hf hh
      apply (hx.filter _).dst_unique he hf
      rw [← (hu _ he).2,← (hu _ hf).2]
      exact congrArg (fun i => rank a.2 (Direct.right i)) hh
  · refine ⟨?_,?_,?_⟩
    · intro e he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      exact (hv _ hx).1
    · rw [project,List.map_map]
      apply (hx.filter _).nodup.map_on
      intro e he f hf hh
      apply (hx.filter _).dst_unique he hf
      rw [← (hv _ he).2,← (hv _ hf).2]
      exact congrArg (fun i => rank a.2 (Direct.left i)) hh
    · rw [project,List.map_map]
      apply (hx.filter _).nodup.map_on
      intro e he f hf hh
      apply (hx.filter _).src_unique he hf
      rw [← (hv _ he).2,← (hv _ hf).2]
      exact congrArg (fun i => rank a.2 (Direct.right i)) hh

end WM.Mirror
