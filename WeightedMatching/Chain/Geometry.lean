import WeightedMatching.Growth.Accounts
import WeightedMatching.Growth.Absorb
namespace WM.Chain
open Stage (Limits)
open Growth (Level)
noncomputable section

structure Geometry (D J r : ℕ) (p : ℕ → Limits) : Prop extends Level D J r p where
  width : ∀ L, 128*L ≤ (p L).n
  space : ∀ L, 4^(r+1)*(p L).n+3≤(p L).bits
  depth : ∀ L, (p L).d+r=(p L).last
  ports : ∀ L, (p L).ports=Cable.width (Canopy.height D)
  mass : ∃ C : ℕ, ∀ L, (p L).mass≤(C:ℝ)*(Ruler.size L:ℝ)

variable {D J r : ℕ} {p : ℕ → Limits}
namespace Geometry

theorem room (h : Geometry D J r p) (L : ℕ) : Cable.room (p L).bits (p L).n := by
  have hh := h.space L
  have ht := Nat.mul_le_mul_right (p L).n
    (Nat.le_self_pow (Nat.succ_ne_zero r) 4)
  exact (Nat.add_le_add_right ht _).trans hh

theorem upper (h : Geometry D J r p) :
    ∃ M : ℕ, ∀ L : ℕ, M≤L → (p L).mass≤(Ruler.size (p L).k:ℝ)^3 := by
  obtain ⟨C,hC⟩ := h.mass
  refine ⟨C,fun L hL => (hC L).trans ?_⟩
  rw [h.exact L,pow_succ]
  have hm : C≤Ruler.size L := hL.trans (Nat.lt_two_pow_self.le)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hm.trans (Nat.le_self_pow (by decide : 2≠0) _))) (by positivity)

theorem child (h : Geometry D J (r+1) p) : Geometry D J r (fun L => (plan D J r (p L)).child) := by
  refine ⟨h.toLevel.child,?_,?_,?_,fun _ => rfl,?_⟩
  · intro L; have := h.width L; change _ ≤ 4*(p L).n; omega
  · intro L; have := h.space L
    rw [pow_succ,mul_assoc] at this
    exact this
  · intro L
    change (p L).d+1+r=_
    rw [add_assoc,add_comm 1]; exact h.depth L
  · obtain ⟨C,hC⟩ := h.mass
    refine ⟨(4*Canopy.height D+1)*C,fun L => ?_⟩
    change Atlas.amplification D*(p L).mass≤_
    have hn : 0≤Atlas.amplification D := by unfold Atlas.amplification; positivity
    apply (mul_le_mul_of_nonneg_left (hC L) hn).trans
    unfold Atlas.amplification; push_cast; exact (mul_assoc ..).ge

theorem sound (h : Geometry D J (r+1) p) (hD : 1≤D) (hr : J*(r+1)+2 ≤ 2*D) :
    ∃ M : ℕ, ∀ L : ℕ, M≤L → (plan D J r (p L)).Sound := by
  obtain ⟨N,hN⟩ := h.toLevel.total.compare hD (p:=1) (q:=2)
    (by unfold Growth.sizeDegree; omega)
  obtain ⟨C,hC⟩ := h.upper
  refine ⟨N+C+5*D+16,fun L hL => ?_⟩
  have ht := hN L (by omega); rw [pow_one] at ht
  refine ⟨?_,h.room L,?_,?_,?_,?_,?_,hC L (by omega)⟩
  · change (p L).d<(p L).last; have := h.depth L; omega
  · change Ruler.Wide D (p L).n (p L).k
    rw [h.exact]; exact ⟨hD,by omega,by omega,h.width _⟩
  · change 3*(p L).m+1≤3*(p L).m+length D J r (req (p L))+1; omega
  · change _≤Ruler.size (p L).k^2; rw [h.exact]; exact ht
  · exact pow_pos (Sizing.root_pos D (p L).k) _
  · change length D J r (req (p L))≤3*(p L).m+length D J r (req (p L))+1; omega

theorem ready (h : Geometry D J r p) (hD : 1≤D) (hr : J*r+2 ≤ 2*D) :
    ∃ M : ℕ, ∀ L : ℕ, M≤L → Ready D J r (p L) := by
  induction r generalizing p with
  | zero =>
    exact ⟨0,fun L _ => ⟨h.room L,h.depth L⟩⟩
  | succ r ih =>
    obtain ⟨N,hN⟩ := h.sound hD hr
    obtain ⟨C,hC⟩ := ih h.child (by rw [Nat.mul_succ] at hr; omega)
    exact ⟨N+C,fun L hl => ⟨h.ports L,hN L (by omega),hC L (by omega)⟩⟩
end Geometry
end
end WM.Chain
