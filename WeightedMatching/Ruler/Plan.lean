import WeightedMatching.Ruler.Models
namespace WM.Ruler
open Sizing Layer Finset
noncomputable section
variable {D n L N i j : ℕ} {B : Base} {e : Arc}
theorem final_ratio (h : Wide D n L) (b : Limits B n L N) (he : e ∈ B.E) :
    ((2*(root D L:ℝ)+1)*N) ≤ e.2/τ D L N (depth D) := by
  have hr : (2*(root D L:ℝ)+1)*(size L:ℝ)^10 < (root D L:ℝ)^depth D := by exact_mod_cast h.last
  have hn := b.pos; have hm := size_pos L
  apply le_trans _ (div_le_div_of_nonneg_right (b.lower _ he) (b.scale D _).le)
  rw [τ,div_div_eq_mul_div,div_mul_eq_mul_div,one_mul,div_div,← pow_add]
  rw [le_div_iff₀ (by positivity)]
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg N)).trans_eq (mul_comm _ _)

theorem done (h : Wide D n L) (b : Limits B n L N) :
    Tower.Done N (model h b (depth D) le_rfl) := by
  let G := model h b (depth D) le_rfl
  intro e he
  have hm : e.2/G.τ < (G.copies e:ℝ)+1 := le_floor (G.upper _ he)
  have hk : 2*(root D L:ℝ)*N + 1 ≤ (2*(root D L:ℝ)+1)*N := by
    rw [add_mul,one_mul]; exact add_le_add_left (by exact_mod_cast b.pos) _
  have hl := (hk.trans (final_ratio h b he)).trans_lt hm
  exact_mod_cast (lt_of_add_lt_add_right hl : 2*(root D L:ℝ)*N < G.copies e)

theorem plan (h : Wide D n L) (b : Limits B n L N) (he : i+j=depth D) :
    Tower.Plan N (model h b i (by omega)) j := by
  induction j generalizing i with
  | zero => simp only [add_zero] at he; subst i; exact .top (done h b)
  | succ j ih =>
    exact .push (budget h b _) (next h b (by omega)) (ih (i:=i+1) (by omega))

def bottom (h : Wide D n L) (b : Limits B n L N) := model h b 0 (Nat.zero_le _)

theorem start (h : Wide D n L) (b : Limits B n L N) : small (bottom h b) N B.E id 0 := by
  let G := bottom h b
  have hp : (mass B.E G.copies:ℝ)*G.τ ≤ (size L:ℝ)^5 := by
    rw [mass,Nat.cast_sum,sum_mul]
    exact (sum_le_sum fun _ he => G.copies_le he).trans b.total
  have hn : (N:ℝ)*G.τ = (size L:ℝ)^5 := by
    change (N:ℝ)*τ D L N 0=_
    have := b.pos; rw [τ,pow_zero,mul_one,mul_div_cancel₀ _ (by positivity)]
  have ht := (mul_le_mul_iff_left₀ G.scale).mp (hp.trans_eq hn.symm)
  have hu : mass B.E G.copies ≤ N := by exact_mod_cast ht
  apply le_trans (Nat.add_le_add_right (mass_mono G.copies (active_sub B.E id)) 0)
  rw [add_zero]
  exact hu.trans (Nat.le_mul_of_pos_left _ (by have := G.a.ok.factor; omega : 0<2*G.a.θ))

theorem data (h : Wide D n L) (b : Limits B n L N) {vs : List ℕ} {l : List Arc}
    (hd : vs.Nodup) (hp : vs.toFinset=B.X) (hu : l.Nodup) (he : l.toFinset=B.E) :
    Tower.Data (bottom h b) N (depth D) vs l :=
  ⟨b.cover,b.nonempty,b.vertices,hd,hp,hu,he,plan h b (i:=0) (zero_add _),start h b⟩
end
end WM.Ruler
