import WeightedMatching.Semantics

/-! An ordered scan. The remaining suffix may appear in the invariant
and in the accounting, and the final credit is retained. -/
namespace WM.Machine.Code
variable {W Γ A B : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {l : Γ → List A} {z : Γ → B} {f : Γ × B × A → B}

theorem scan_result (ls : Code W l) (init : Code W z) (body : Code W f) (x : Γ)
    (P : List A → B → Prop) (pay : List A → B → ℕ) (charge : A → ℕ)
    (hz : P (l x) (z x)) (h : ∀ a r, List.IsSuffix (a::r) (l x) → ∀ t, P (a::r) t →
      P r (f (x,t,a)) ∧ body.time (x,t,a) + pay r (f (x,t,a)) ≤ pay (a::r) t + charge a) :
    let y := (l x).foldl (fun t a => f (x,t,a)) (z x)
    P [] y ∧ (scan ls init body).time x + pay [] y ≤
      ls.time x + init.time x + pay (l x) (z x) + ((l x).map charge).sum + 6*(l x).length+2 := by
  have aux : ∀ r, List.IsSuffix r (l x) → ∀ t, P r t →
      let y := r.foldl (fun t a => f (x,t,a)) t
      P [] y ∧ (runScan (fun s a => body.run (x,s,a)) r t).time + pay [] y ≤
        pay r t + (r.map charge).sum + 6*r.length+1 := by
    intro r
    induction r with
    | nil => intro _ t ht; exact ⟨ht,by simp [runScan,Nat.add_comm]⟩
    | cons a r ih =>
      intro hr t ht
      obtain ⟨hu,hc⟩ := h a r hr t ht
      obtain ⟨hy,hb⟩ := ih ((List.suffix_cons _ _).trans hr) _ hu
      refine ⟨hy,?_⟩
      simp only [runScan,value,List.map_cons,List.sum_cons,List.length_cons,List.foldl_cons]
      unfold time at hc; omega
  obtain ⟨hy,hb⟩ := aux _ (List.suffix_refl _) _ hz
  refine ⟨hy,?_⟩
  simp only [time,run,value]; omega

theorem scan_rate (ls : Code W l) (init : Code W z) (body : Code W f) (x : Γ)
    (P : List A → B → Prop) (pay : B → ℕ) (c : ℕ)
    (hz : P (l x) (z x)) (h : ∀ a r, List.IsSuffix (a::r) (l x) → ∀ t, P (a::r) t →
      P r (f (x,t,a)) ∧ body.time (x,t,a) + pay (f (x,t,a)) ≤ pay t + c) :
    let y := (l x).foldl (fun t a => f (x,t,a)) (z x)
    P [] y ∧ (scan ls init body).time x + pay y ≤
      ls.time x + init.time x + pay (z x) + (6+c)*(l x).length+2 := by
  obtain ⟨hy,hb⟩ := scan_result ls init body x P (fun _ => pay) (fun _ => c) hz h
  refine ⟨hy,?_⟩
  have he : ∀ l : List A, (l.map (fun _ => c)).sum = c*l.length := by
    intro r; induction r with
    | nil => simp
    | cons _ _ ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
  rw [he] at hb; rw [Nat.add_mul]; omega
end WM.Machine.Code
