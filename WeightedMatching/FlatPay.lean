import WeightedMatching.Scalar
import WeightedMatching.Pay

namespace WM.Machine.Code
variable {W Γ A B : Type} [Field W] [LinearOrder W]
variable {l : Γ → List A} {f : Γ × A → List B}

theorem flatMap_pay (p : Code W l) (q : Code W f) (x : Γ) (c k : ℕ)
    (h : ∀ a ∈ l x, q.time (x,a) ≤ c+k*(f (x,a)).length) :
    (p.flatMap q).time x ≤ p.time x + (50+c)*(l x).length + 6 +
      (38+k)*((l x).flatMap fun a => f (x,a)).length := by
  rw [flatMap,time_castFun,backward,time_castFun]
  let charge := fun a => 25+c+(38+k)*(f (x,a)).length
  apply le_trans (scan_pay _ _ _ _ charge (fun _ => 0) (fun _ => True) trivial ?_)
  · have hh : ∀ r : List A, (r.map charge).sum =
        (25+c)*r.length + (38+k)*(r.flatMap fun a => f (x,a)).length := by
      intro r
      induction r with
      | nil => simp
      | cons a r ih =>
        rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.flatMap_cons,List.length_append]
        unfold charge; simp only [Nat.mul_add,Nat.mul_one]; omega
    rw [List.map_reverse,List.sum_reverse,List.length_reverse,hh,time_atom]; simp only [WM.Machine.Op.steps]
    have := rev_le p x
    simp only [Nat.add_mul]
    omega
  · intro a ha b _
    refine ⟨?_,trivial⟩
    simp only [Nat.add_zero]
    have := h a (List.mem_reverse.mp ha)
    apply le_trans (append_le _ _ _)
    unfold charge; scalar_time; simp only [Nat.add_mul]; omega

end WM.Machine.Code
