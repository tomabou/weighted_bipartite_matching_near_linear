import WeightedMatching.Semantics

/-! Ordered scans with inductive histories. The predicate receives
the exact elapsed time, including the loop overhead. -/
namespace WM.Machine.Code
variable {W Γ A B : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {l : Γ → List A} {z : Γ → B} {f : Γ × B × A → B}

theorem scan_trace (ls : Code W l) (init : Code W z) (body : Code W f) (x : Γ)
    (P : List A → B → ℕ → Prop) (hz : P (l x) (z x) 0)
    (h : ∀ a r, List.IsSuffix (a::r) (l x) → ∀ t j, P (a::r) t j →
      P r (f (x,t,a)) (j+body.time (x,t,a)+6)) :
    let y := (l x).foldl (fun t a => f (x,t,a)) (z x)
    ∃ j, P [] y j ∧ (scan ls init body).time x = ls.time x + init.time x + j + 2 := by
  have aux : ∀ r, List.IsSuffix r (l x) → ∀ t j, P r t j →
      let y := r.foldl (fun t a => f (x,t,a)) t
      ∃ k, P [] y k ∧ j+(runScan (fun t a => body.run (x,t,a)) r t).time = k+1 := by
    intro r
    induction r with
    | nil => intro _ t j ht; exact ⟨j,ht,rfl⟩
    | cons a r ih =>
      intro hr t j ht
      obtain ⟨k,ho,hk⟩ := ih ((List.suffix_cons _ _).trans hr) _ _ (h a r hr t j ht)
      refine ⟨k,ho,?_⟩
      simp only [runScan,value]; unfold time at hk; omega
  obtain ⟨k,ho,hk⟩ := aux _ (List.suffix_refl _) _ _ hz
  exact ⟨k,ho,by simp only [time,run,value]; omega⟩
end WM.Machine.Code
