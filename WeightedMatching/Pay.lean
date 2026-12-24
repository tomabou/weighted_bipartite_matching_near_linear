import WeightedMatching.ScanInv

/-! A denotation-indexed scan may spend credit from the current
element and carry unused credit in the accumulator. -/
namespace WM.Machine
variable {A B Γ W : Type}

theorem runScan_pay (f : B → A → Run B) (l : List A) (z : B)
    (charge : A → ℕ) (credit : B → ℕ) (P : B → Prop) (hz : P z)
    (h : ∀ a ∈ l, ∀ t, P t → (f t a).time + credit (f t a).val ≤ charge a + credit t ∧
      P (f t a).val) :
    (runScan f l z).time ≤ (l.map charge).sum + 6*l.length + credit z + 1 := by
  induction l generalizing z with
  | nil => simp [runScan]
  | cons a l ih =>
    obtain ⟨ha,hp⟩ := h a List.mem_cons_self z hz
    have hl := ih (f z a).val hp fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    simp only [runScan,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

namespace Code
variable [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable {l : Γ → List A} {z : Γ → B} {f : Γ × B × A → B}

theorem scan_pay (ls : Code W l) (init : Code W z) (body : Code W f) (x : Γ)
    (charge : A → ℕ) (credit : B → ℕ) (P : B → Prop) (hz : P (z x))
    (h : ∀ a ∈ l x, ∀ t, P t → body.time (x,t,a) + credit (f (x,t,a)) ≤ charge a + credit t ∧
      P (f (x,t,a))) :
    (ls.scan init body).time x ≤ ls.time x + init.time x + ((l x).map charge).sum +
      6*(l x).length + credit (z x) + 2 := by
  simp only [time,run,value]
  have hh := runScan_pay (fun t a => body.run (x,t,a)) (l x) (z x) charge credit P hz (by
    simp only [value]; exact h)
  omega

theorem map_pay {b : Γ × A → B} (ls : Code W l) (body : Code W b) (x : Γ)
    (charge : A → ℕ) (h : ∀ a ∈ l x, body.time (x,a) ≤ charge a) :
    (ls.map body).time x ≤ ls.time x + ((l x).map charge).sum + 43*(l x).length + 6 := by
  unfold map
  rw [time_castFun]
  apply le_trans (rev_le _ x)
  have hlen : ((l x).foldl (fun s a => b (x,a) :: s) []).length = (l x).length := by
    rw [← List.foldl_map (f := fun a => b (x,a)) (g := fun s a => a :: s), foldCons,
      List.length_reverse, List.length_map]
  rw [hlen]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (scan_pay _ _ _ _ (fun a => charge a + 18) (fun _ => 0) (fun _ => True) trivial ?_) _) _)
  · have he : ∀ l : List A, (l.map (fun a => charge a + 18)).sum = (l.map charge).sum + 18*l.length := by
      intro t; induction t with
      | nil => rfl
      | cons a t ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
    rw [he,time_atom]; simp only [WM.Machine.Op.steps]
    omega
  · intro a ha t _
    have := h a ha
    simp only [arg,fst,snd,binary,time_seq,time_pair,time_atom,WM.Machine.Op.steps]
    exact ⟨by omega,trivial⟩

end Code
end WM.Machine
