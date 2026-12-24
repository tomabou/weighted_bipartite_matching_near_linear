import WeightedMatching.Layer.Delete
namespace WM.Layer
open Finset Route.Refine Route.Cut
open Route (Verts)
noncomputable section
variable {G : Model} {H : SetE} {r q s : Owners} {b : Notice} {j v : ℕ}
def up (s : Owners) (b : Notice) : Owners :=
  fun v => if v=b.2.1 then s b.1 else s v

variable (h : Change G.X G.a.n r b q)
include h

theorem unchanged (s : Owners) (hv : v ∈ names G.X r) : up s b v=s v := by
  have hne : v ≠ b.2.1 := by rintro rfl; exact h.new hv
  rw [up,if_neg hne]
theorem composed (s : Owners) (v : ℕ) (hv : v ∈ G.X) : up s b (q v)=s (r v) := by
  by_cases hs : v ∈ moved b
  · simp [h.target hs,h.source hs,up]
  · rw [h.keep hv hs,unchanged h s (name _ hv)]
theorem region_new (s : Owners) :
    region G q (up s b) (s b.1)=insert b.2.1 (region G r s (s b.1)) := by
  ext v
  simp only [region,mem_insert,mem_fiber,h.growing]
  by_cases he : v=b.2.1 <;> simp [up,he]
theorem region_other (hj : j ≠ s b.1) :
    region G q (up s b) j=region G r s j ∧
      ∀ v ∈ region G r s j, count G.X q v=count G.X r v := by
  have he : region G q (up s b) j = region G r s j := by
    ext v
    simp only [region,mem_fiber,h.growing,mem_insert]
    by_cases hv : v=b.2.1
    · simp [up,hv,hj.symm,h.new]
    · simp [up,hv]
  refine ⟨he,fun v hv => ?_⟩
  obtain ⟨hm,hi⟩ := mem_fiber.mp hv
  have ho : v ≠ b.1 := fun h' => hj (hi.symm.trans (congrArg s h'))
  have hn : v ≠ b.2.1 := fun h' => h.new (h' ▸ hm)
  rw [count,count,h.other ho hn]
theorem labels (s : Owners) {t : Labels} (hf : Route.Tally.Fit G.a.n (names G.X r))
    (ht : LabelsOK G.a.n (names G.X r) s t) :
    LabelsOK G.a.n (names G.X q) (up s b) (Trie.put G.a.n t (b.2.1,s b.1)) := by
  rw [h.growing]
  intro v hv
  rcases mem_insert.mp hv with hv|hv
  · subst v; rw [read_put _ _ h.fit h.fit,up,if_pos rfl,if_pos rfl]
  · rw [read_put _ _ h.fit (hf _ hv),up,ht _ hv]
theorem fit_next (hf : Route.Tally.Fit G.a.n (names G.X r)) :
    Route.Tally.Fit G.a.n (names G.X q) := by
  rw [h.growing]
  intro i hi
  exact (mem_insert.mp hi).elim (fun e => e ▸ h.fit) (hf _)
theorem delta (hs : H ⊆ G.E) (s : Owners) :
    Delta G H r s H q (up s b) (s b.1) (touch H (moved b)) (touch H (moved b)) := by
  refine ⟨hs,hs,touch_sub ..,touch_sub ..,rfl,composed h s,?_,?_,?_⟩
  · intro e he
    obtain ⟨he,hm⟩ := mem_sdiff.mp he
    obtain ⟨hl,hr⟩ := G.ends _ (hs he)
    exact ⟨h.keep hl (fun hu => hm (mem_touch.mpr ⟨he,.inl hu⟩)),
      h.keep hr (fun hu => hm (mem_touch.mpr ⟨he,.inr hu⟩))⟩
  · intro e he
    exact (mem_touch.mp he).2.imp (fun hx => congrArg s (h.source hx)) (fun hx => congrArg s (h.source hx))
  · intro e he
    obtain ⟨hl,hr⟩ := G.ends _ (hs (mem_touch.mp he).1)
    rw [composed h s _ hl,composed h s _ hr]
    exact (mem_touch.mp he).2.imp (fun hx => congrArg s (h.source hx)) (fun hx => congrArg s (h.source hx))

theorem active_up (hs : H ⊆ G.E) (s : Owners) : active H (up s b ∘ q)=active H (s ∘ r) :=
  active_eq (B := G.toBase) hs (composed h s)
theorem active_next (hs : H ⊆ G.E) : active H r ⊆ active H q := by
  intro e he
  obtain ⟨hm,hne⟩ := mem_active.mp he
  obtain ⟨hl,hr⟩ := G.ends _ (hs hm)
  exact mem_active.mpr ⟨hm,fun he => hne (h.finer _ hl _ hr he)⟩

theorem old_degree (hs : H ⊆ G.E) (p : Arc → ℕ) (hv : v ∈ names G.X r) :
    degree H p q v ≤ degree H p r v := by
  have hn : v ≠ b.2.1 := fun he => h.new (he ▸ hv)
  have he (j : ℕ) (hj : j ∈ G.X) :
      (if q j=v then 1 else 0:ℕ) ≤ (if r j=v then 1 else 0:ℕ) := by
    by_cases hx : j ∈ moved b
    · simp [h.target hx,hn.symm]
    · rw [h.keep hj hx]
  refine sum_le_sum fun e hm => Nat.mul_le_mul_left _ ?_
  obtain ⟨hl,hr⟩ := G.ends _ (hs hm)
  exact Nat.add_le_add (he _ hl) (he _ hr)

theorem smaller (hs : H ⊆ G.E) (s : Owners) : Smaller G H r s H q (up s b) := by
  intro v hv
  have hn : v ≠ b.2.1 := fun he => h.new (he ▸ hv)
  have hh : G.pad q v ≤ G.pad r v := by
    rw [Model.pad,h.apart hn]; exact Nat.mul_le_mul_left _ (volume_mono _ sdiff_subset)
  change Route.Patch.need G.a _ ((G.world q H).partOf (up s b) (s v)) _ ≤
    Route.Patch.need G.a _ ((G.world r H).partOf s (s v)) _
  rw [← unchanged h s hv,Model.need hs,active_up h hs,unchanged h s hv,Model.need hs]
  exact Nat.add_le_add hh (Nat.mul_le_mul_left _ (old_degree h ((active_sub ..).trans hs) _ hv))

end
end WM.Layer
