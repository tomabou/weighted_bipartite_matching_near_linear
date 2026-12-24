import WeightedMatching.Circulation.Forest

/-! One more tight edge in the shortest path search. -/
namespace WM.Circ
noncomputable section

variable {n : ℕ} {E : G} {C t : Table} {a b : A} {s : Search ℝ}

def crossing (n : ℕ) (C : Table) (s : Search ℝ) (b : A) :=
  0 < left n C b ∧ known s.1 (tail b) ∧ ¬known s.1 (head b)

theorem grow_alt (h : Inv n E C a s) (hb : b.1 ∈ E) (hx : crossing n C s b)
    (t : Table) (ht : lookup s.1 (tail b) = some t) :
    Alt n E C a ((head b,send n t b)::s.1,shift n s.1 s.2 (0-gain n s.2 b))
      (head b) (send n t b) := by
  have hv := h.paths _ _ ht
  have hl : 0 < left n t b := by
    unfold left
    rw [hv.boundary hb hx.2.2]
    exact hx.1
  refine ⟨fun f hf => (total_send h.fit hb hf hl).trans (hv.cap _ hf),?_,?_⟩
  · intro z
    rw [flux_send h.fit hb hl,hv.balance]
    ring
  · intro f hf hn
    by_cases he : f = b.1
    · subst f
      have ht' := hx.2.1
      have hh := hx.2.2
      unfold known at ht' hh
      have hz := h.gain_shift hb (0-gain n s.2 b)
      rw [if_pos ht',if_neg hh] at hz
      have hg := gain_zero (b := b) (hz.trans (by ring))
      refine ⟨?_,?_,hg⟩
      · rw [known_cons]
        unfold tail at ht'
        unfold head
        split <;> rename_i hh' <;> first | exact Or.inl rfl | exact Or.inr (by simpa [known,hh'] using ht')
      · rw [known_cons]
        unfold tail at ht'
        unfold head
        split <;> rename_i hh' <;> first | exact Or.inl rfl | exact Or.inr (by simpa [known,hh'] using ht')
    · rw [send_caps h.fit hb hf,if_neg he] at hn
      obtain ⟨hu,hw,hz⟩ := h.support_shift hv (0-gain n s.2 b) hf hn
      exact ⟨(known_cons _ _ _ _).mpr (.inr hu),(known_cons _ _ _ _).mpr (.inr hw),hz⟩

theorem Inv.extend (h : Inv n E C a s) (hb : b.1 ∈ E) (hx : eligible n C s.1 b)
    (hn : ¬known s.1 (tail a)) (hg : 0-gain n s.2 b < gain n s.2 a)
    (hm : ∀ c : A, c.1 ∈ E → eligible n C s.1 c → gain n s.2 c ≤ gain n s.2 b) :
    Inv n E C a (Circ.extend n s b) := by
  have hu : crossing n C s b := (eligible_iff _ _ _ _).mp hx
  obtain ⟨t,ht⟩ : ∃ t, lookup s.1 (tail b) = some t := by
    cases he : lookup s.1 (tail b) with
    | none => exact ((lookup_none _ _).mp he hu.2.1).elim
    | some t => exact ⟨t,rfl⟩
  unfold Circ.extend
  simp only [ht,Option.getD_some]
  refine ⟨h.fit,h.mem,h.dual_shift (sub_nonneg.mpr (h.dual b hb hu.1))
    (fun c hc hx' => by linarith only [hm c hc hx']),?_,?_,?_,?_⟩
  · rw [h.gap_shift hn]
    exact sub_nonneg.mpr hg.le
  · exact (known_cons _ _ _ _).mpr (.inr h.root)
  · intro v hv
    rcases (known_cons _ _ _ _).mp hv with rfl | hv
    · exact head_mem hb
    · exact h.subset _ hv
  · intro v q hq
    rw [lookup_cons] at hq
    cases he : lookup s.1 v with
    | none =>
      rw [he] at hq
      by_cases he' : head b = v
      · subst v
        simp at hq
        subst q
        exact grow_alt h hb hu t ht
      · simp [he'] at hq
    | some q' =>
      rw [he] at hq
      have he' : q' = q := Option.some.inj hq
      subst q'
      have ha := h.paths _ _ he
      refine ⟨ha.cap,ha.balance,fun f hf hne => ?_⟩
      obtain ⟨hw,hy,hz⟩ := h.support_shift ha (0-gain n s.2 b) hf hne
      exact ⟨(known_cons _ _ _ _).mpr (.inr hw),(known_cons _ _ _ _).mpr (.inr hy),hz⟩

end
end WM.Circ
