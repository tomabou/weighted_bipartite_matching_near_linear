import WeightedMatching.HK.Pass
import WeightedMatching.Index

/-! Initialize both arrays, then install each edge in the list of its
left endpoint. No property of the incoming scratch contents is assumed. -/
namespace WM.HK
open Machine

variable {W : Type}

def clear (s : RAM W) (i : ℕ) : RAM W := (put s.1 i (0,[],[]),put s.2 i none)
def wipe (vs : List ℕ) (s : RAM W) := vs.foldl clear s

def install (s : RAM W) (e : Edge W) : RAM W :=
  let t := e::row s (src e)
  (put s.1 (src e) (0,t,t),s.2)

def setup (vs : List ℕ) (E : Edges W) (s : RAM W) := E.foldl install (wipe vs s)

variable {s : RAM W} {G : Instance W} {E : Edges W} {vs : List ℕ} {u : ℕ} {e : Edge W}

theorem wiped (s : RAM W) (hu : u ∈ vs) :
    (wipe vs s).1 u = (0,[],[]) ∧ (wipe vs s).2 u = none := by
  induction vs using List.reverseRecOn with
  | nil => contradiction
  | append_singleton vs a ih =>
    have he : wipe (vs++[a]) s = clear (wipe vs s) a := by simp [wipe]
    rw [he]
    by_cases hh : u = a
    · simp [clear,hh]
    · simpa only [clear,get_ne hh] using ih (by simpa [hh] using hu)

@[simp] theorem row_install : row (install s e) u =
    if u = src e then e :: row s u else row s u := by
  by_cases he : u = src e <;> simp [row,install,put,he]

theorem sum_install (he : src e < G.l) (s : RAM W) :
    (∑ u ∈ Finset.range G.l, (row (install s e) u).length) =
      (∑ u ∈ Finset.range G.l, (row s u).length) + 1 := by
  have hA : ∀ u ∈ Finset.range G.l,
      (row (install s e) u).length = (row s u).length + (if u = src e then 1 else 0) := by
    intro u _
    by_cases hu : u = src e <;> simp [hu]
  rw [Finset.sum_congr rfl hA,Finset.sum_add_distrib]
  simp [he]

structure Built (G : Instance W) (E : Edges W) (s : RAM W) : Prop where
  zero : ∀ i < G.l, label s i = 0 ∧ rest s i = row s i
  empty : ∀ i < G.l, s.2 i = none
  present : ∀ e ∈ E, e ∈ row s (src e)
  valid : ∀ i < G.l, ∀ e ∈ row s i, e ∈ G.edges ∧ src e = i
  card : (∑ i ∈ Finset.range G.l, (row s i).length) = E.length

theorem built_wipe (G : Instance W) (s : RAM W) :
    Built G [] (wipe (List.range G.l) s) := by
  have h (i : ℕ) (hi : i < G.l) := wiped s (List.mem_range.mpr hi)
  refine ⟨?_,fun _ hi => (h _ hi).2,by simp,?_,?_⟩
  · intro i hi
    simp [label,rest,row,(h i hi).1]
  · intro i hi
    simp [row,(h i hi).1]
  · exact Finset.sum_eq_zero fun i hi => by simp [row,(h _ (Finset.mem_range.mp hi)).1]

theorem Built.next (h : Built G E s) (he : e ∈ G.edges) :
    Built G (E++[e]) (install s e) := by
  refine ⟨?_,h.empty,?_,?_,?_⟩
  · intro i hi
    by_cases hh : i = src e
    · simp [install,hh,rest,label,row]
    · simpa only [install,rest,label,row,get_ne hh] using h.zero i hi
  · intro a ha
    rw [row_install]
    rcases List.mem_append.mp ha with ha | ha
    · split
      · exact List.mem_cons_of_mem _ (h.present _ ha)
      · exact h.present _ ha
    · simp only [List.mem_singleton] at ha
      simp [ha]
  · intro i hi a ha
    rw [row_install] at ha
    split at ha
    · rename_i hh
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨he,hh.symm⟩
      · exact h.valid _ hi _ ha
    · exact h.valid _ hi _ ha
  · rw [sum_install (G.bounds e he).1,h.card,List.length_append]
    rfl

theorem setup_built (s : RAM W) (he : E ⊆ G.edges) :
    Built G E (setup (List.range G.l) E s) := by
  induction E using List.reverseRecOn with
  | nil => exact built_wipe _ _
  | append_singleton E e ih =>
    have h := (ih (fun _ h => he (List.mem_append_left _ h))).next (e := e) (he (by simp))
    unfold setup at *
    rw [List.foldl_append]
    exact h

theorem initial_live (G : Instance W) (s : RAM W) (hb : G.l = G.r) (H : ℕ) :
    Live G (false,H) (List.range G.l,[],[]) (setup (List.range G.l) G.edges s) [] := by
  let t := setup (List.range G.l) G.edges s
  have h : Built G G.edges t := setup_built _ (List.Subset.refl _)
  have hs : Stored G t [] := by
    refine ⟨Matching.nil _,?_⟩
    intro i hi e
    simp [h.empty i (hi.trans_eq hb.symm)]
  have hr : Rows G t := by
    refine ⟨h.present,?_,h.valid,fun i hi => (congrArg List.length (h.zero i hi).2).le,h.card.le⟩
    intro i hi
    rw [(h.zero i hi).2]
    exact h.valid i hi
  have hl : Labels G t (false,H) := by
    refine ⟨fun i hi => (h.zero i hi).1.trans_le (Nat.zero_le _),?_,?_,by simp⟩
    · intro e he
      rw [(h.zero _ (G.bounds _ he).1).1]
      exact Nat.zero_le _
    · intro e he _
      rw [(h.zero _ (G.bounds _ he).1).2]
      exact hr.present _ he
  have hf : Free G [] (List.range G.l ++ []) := by
    rw [List.append_nil]
    exact ⟨List.nodup_range,by simp,by simp⟩
  exact restart_live (us := List.range G.l) (fs := []) (m := (false,H))
    ⟨by simp⟩ hs hr hf (by simp) (fun _ => hl)

end WM.HK
