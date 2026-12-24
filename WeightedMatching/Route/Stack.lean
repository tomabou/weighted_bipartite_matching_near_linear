import WeightedMatching.Route.Send

namespace WM.Route
open Machine Trie

structure Stack (x : Settings) (E : Edges) (r : Rows) (f : Flow) (u : ℕ) (p : Path) (v : ℕ) : Prop where
  walk : Walk E u p v
  desc : ∀ d ∈ p, Descent x r d
  ready : ∀ d ∈ p, avail x f d

variable {x : Settings} {V : Verts} {E : Edges} {r : Rows} {f : Flow}
  {u v : ℕ} {a d : Dart} {p : Path}

theorem Stack.empty : Stack x E r f u [] u := ⟨.nil,by simp,by simp⟩

theorem Stack.order (h : Stack x E r f u p v) :
    ht x r u = ht x r v + p.length ∧
    ∀ a ∈ p, ht x r v ≤ ht x r (head a) := by
  obtain ⟨hw,hd,ha⟩ := h
  induction hw with
  | nil => simp
  | @step d p _ _ ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun a ha => hd _ (List.mem_cons_of_mem _ ha)) (fun a hb => ha _ (List.mem_cons_of_mem _ hb))
    have hh := hd d List.mem_cons_self
    unfold Descent at hh
    constructor
    · rw [List.length_cons]; omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact le_rfl
      · exact le_trans (by omega) (h₂ _ ha)

theorem Stack.fresh (h : Stack x E r f u p (tail d)) (hd : Descent x r d) :
    d.1 ∉ p.map Prod.fst := by
  intro he
  obtain ⟨a,ha,he'⟩ := List.mem_map.mp he
  have h₁ := h.order.2 a ha
  have h₂ := h.desc a ha
  unfold Descent at *
  rcases dart_eq he' with rfl|rfl
  · omega
  · rw [tail_rev,head_rev] at h₂
    omega

theorem Stack.aug (h : Stack x E r f u p v) : Augment x E f p := by
  refine ⟨?_,fun a ha => ⟨h.walk.mem _ ha,h.ready _ ha⟩⟩
  obtain ⟨hw,hd,ha⟩ := h
  induction hw with
  | nil => simp
  | @step d p hw _ ih =>
    have hh : Stack x E r f u p (tail d) :=
      ⟨hw,fun a hh => hd _ (List.mem_cons_of_mem _ hh),fun a hh => ha _ (List.mem_cons_of_mem _ hh)⟩
    exact List.nodup_cons.mpr ⟨hh.fresh (hd _ List.mem_cons_self),ih hh.desc hh.ready⟩

theorem Stack.push (h : Stack x E r f u p v) (hd : d.1 ∈ E) (he : tail d = v)
    (hl : Descent x r d) (ha : avail x f d) : Stack x E r f u (d::p) (head d) := by
  subst v
  refine ⟨.step h.walk hd,?_,?_⟩
  · intro a hm; rcases List.mem_cons.mp hm with rfl|hm
    · exact hl
    · exact h.desc _ hm
  · intro a hm; rcases List.mem_cons.mp hm with rfl|hm
    · exact ha
    · exact h.ready _ hm

variable (g : Layout x V E)
include g

theorem Stack.vertex (h : Stack x E r f u p v) (hu : u ∈ V) : v ∈ V := by
  cases h.walk with
  | nil => exact hu
  | step _ hd => exact g.dst _ hd

theorem Stack.skip (h : Stack x E r f u p v) (hv : v ∈ V) :
    Stack x E (Route.skip x r v) f u p v := by
  refine ⟨h.walk,?_,h.ready⟩
  intro a ha
  have he := h.walk.mem a ha
  rw [Descent,ht_skip g r hv (g.src _ he),ht_skip g r hv (g.dst _ he)]
  exact h.desc _ ha

theorem Stack.retreat (h : Stack x E r f u (d::p) v) :
    v = head d ∧ Stack x E (raise x r v) f u p (tail d) := by
  have he := h.walk.mem d List.mem_cons_self
  have hh := h.walk.last.symm
  change v = head d at hh
  subst v
  have hx := h.desc d List.mem_cons_self
  unfold Descent at hx
  have hp : Stack x E r f u p (tail d) := by
    refine ⟨?_,fun _ ha => h.desc _ (List.mem_cons_of_mem _ ha),
      fun _ ha => h.ready _ (List.mem_cons_of_mem _ ha)⟩
    cases h.walk with
    | step hw _ => exact hw
  refine ⟨rfl,hp.walk,?_,hp.ready⟩
  intro a ha
  have hb := hp.walk.mem _ ha
  have h₁ := hp.order.2 _ ha
  have h₂ := hp.desc _ ha
  have hn : head a ≠ head d := fun h' => by rw [h'] at h₁; omega
  have hm : tail a ≠ head d := fun h' => by rw [Descent,h'] at h₂; omega
  rw [Descent,ht_raise g r (g.dst _ he) (g.src _ hb),ht_raise g r (g.dst _ he) (g.dst _ hb),
    if_neg hn,if_neg hm]
  exact h₂

end WM.Route
