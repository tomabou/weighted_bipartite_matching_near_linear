import WeightedMatching.Wiring.Log
import WeightedMatching.Registry.Programs
namespace WM.Wiring
open Cable Finset
open Atlas (Keyed Chart Regular)
open Layer (Arc SetE key)
open Oracle (Arcs Lists)
noncomputable section

variable {s : Scene} {d w b n k : ℕ} {l : Arcs} {E H F : SetE} {t : Registry.Book}
    {e : Arc} {f g : Arc → Cable.Row} {C : Chart} {z : Scale.Vec ℕ}

theorem flush_fine (hw : room w n) (ht : Registry.Valid n E H t) (d b : ℕ) :
    Fine w b d (flush d t.1) := by
  intro p hp; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  exact ⟨rfl,hw.out_lt (ht.fit _ hi),nil_fit ..⟩
theorem flushed (ht : Registry.Valid n E H t) (hs : Shows E f (s d)) :
    applyLog (flush d t.1) s d=blank := by
  funext i
  by_cases he : ∃ a ∈ t.1, i=out a
  · obtain ⟨a,ha,rfl⟩ := he
    apply same (p := (d,out a,[])) (List.mem_map_of_mem (f:=fun j => (d,out j,[])) ha)
    intro q hq; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq; simp
  · rw [outside s (fun p hp => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp; exact .inr fun h => he ⟨_,ha,h⟩)]
    exact hs.2 _ fun e hm h => he ⟨_,ht.haveKey _ hm,h⟩

theorem fill_fine (hw : room w n) (hr : Regular n k E) (hl : ∀ e ∈ l, e ∈ E)
    (hf : ∀ e ∈ l, Fits w b (f e)) (d : ℕ) : Fine w b d (fill d l f) := by
  intro p hp; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  exact ⟨rfl,hw.out_lt (hr.data _ (hl _ he)).short,hf _ he⟩
theorem filled (hk : Keyed E) (hl : ∀ e ∈ l, e ∈ E) (hf : ∀ e ∈ l, f e=g e)
    (ho : ∀ e ∈ E, e ∉ l → s d (axis e)=g e)
    (hs : ∀ i, EmptyAt E i → s d i=[]) : Shows E g (applyLog (fill d l f) s d) := by
  constructor
  · intro e he
    by_cases hm : e ∈ l
    · rw [← hf e hm]
      apply same (p := (d,axis e,f e)) (List.mem_map_of_mem (f:=fun a => (d,axis a,f a)) hm)
      intro q hq _ ha; obtain ⟨a,h,rfl⟩ := List.mem_map.mp hq
      exact congrArg f (axis_inj hk he (hl _ h) ha)
    · rw [outside s (fun p hp => by
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
        exact .inr fun h => hm ((axis_inj hk he (hl _ ha) h).symm ▸ ha))]
      exact ho e he hm
  · intro i hi
    rw [outside s (fun p hp => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp; exact .inr (hi _ (hl _ ha)))]
    exact hs _ hi

theorem cleared (hk : Keyed E) (he : e ∈ E) (hs : Shows E f (s d)) :
    Shows (E.erase e) f (change (clear d e) s d) := by
  constructor
  · intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    rw [at_other s (.inr (fun h => hne (axis_inj hk ha he h)))]
    exact hs.1 _ ha
  · intro i hi
    by_cases h : i=axis e
    · subst i; exact at_same (clear d e) s
    rw [at_other s (.inr h)]
    apply hs.2; intro a ha
    by_cases hn : a=e
    · subst a; exact h
    exact hi _ (mem_erase.mpr ⟨hn,ha⟩)

theorem copied (hk : Keyed (insert e (C.a.H ∪ F))) (he : e ∉ C.a.H ∪ F)
    (hs : Wired C F z (s d)) : Wired C (insert e F) z (change (copy d e) s d) := by
  unfold Wired; rw [union_insert]
  have hn : e ∉ C.a.H := fun hm => he (mem_union_left _ hm)
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · rw [edge,if_neg hn]; exact at_same (copy d a) s
    · have hx : a≠e := fun h => he (h ▸ ha)
      rw [at_other s (.inr (fun h => hx (axis_inj hk (mem_insert_of_mem ha) (mem_insert_self ..) h)))]
      exact hs.1 _ ha
  · intro i hi
    rw [at_other s (.inr (hi _ (mem_insert_self ..)))]
    exact hs.2 _ fun _ ha => hi _ (mem_insert_of_mem ha)

theorem clear_fine (hw : room w n) (hr : Regular n k E) (he : e ∈ E) (d b : ℕ) :
    Fine w b d [clear d e] :=
  (Fine.empty w b d).cons (hw.out_lt (hr.data e he).short) (nil_fit ..)
theorem copy_fine (hw : room w n) (hr : Regular n k E) (he : e ∈ E) (d h : ℕ) :
    Fine w (width h) d [copy d e] :=
  (Fine.empty w (width h) d).cons (hw.out_lt (hr.data e he).short) (copies_fits hw (hr.data e he).short h)

end
end WM.Wiring
