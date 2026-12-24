import WeightedMatching.HK.Labels
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Each row has enough credit for its remaining scans and a reset
whenever the label rises. -/
namespace WM.HK
open Machine

variable {W : Type} {G : Instance W} {s : RAM W} {m : Mode}
variable {H i j u k : ℕ} {e : Edge W} {r : Edges W}

theorem Rows.credit_le (h : Rows G s) (H : ℕ) : credit G s H ≤ initialCredit G.m G.l H := by
  have hc : credit G s H ≤ ∑ u ∈ Finset.range G.l,
      (H*((row s u).length+1)+(row s u).length) := by
    refine Finset.sum_le_sum (fun u hu => Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (h.small u (Finset.mem_range.mp hu)))
  apply hc.trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_one]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right h.sum _)) h.sum

theorem credit_node (hu : u < G.l) (H k : ℕ) (r : Edges W) :
    credit G (node s u k r) H + creditAt s H u =
    credit G s H + ((H-k)*((row s u).length+1)+r.length) := by
  have hh : u ∈ Finset.range G.l := Finset.mem_range.mpr hu
  have h : ∀ v ∈ (Finset.range G.l).erase u,
      creditAt (node s u k r) H v = creditAt s H v := by
    intro v hv
    simp only [creditAt,label_node,row_node,rest_node,if_neg (Finset.mem_erase.mp hv).1]
  unfold credit
  rw [← Finset.sum_erase_add _ _ hh,← Finset.sum_erase_add (Finset.range G.l) (creditAt s H) hh,
    Finset.sum_congr rfl h]
  simp only [creditAt,label_node,row_node,rest_node,ite_true]
  omega

@[simp] theorem credit_occupy (G : Instance W) (s : RAM W) (e : Edge W) (H : ℕ) :
    credit G (occupy s e) H = credit G s H := rfl

theorem credit_cut (hu : u < G.l) (hr : rest s u = e::r) (H : ℕ) :
    credit G (cut s u) H + 1 = credit G s H := by
  have h := credit_node (s := s) hu H (label s u) (rest s u).tail
  simp only [creditAt,hr,List.length_cons,List.tail_cons] at h
  rw [cut,hr,List.tail_cons]
  omega

theorem credit_raise (hu : u < G.l) (hr : rest s u = []) (hl : label s u < H) :
    credit G (raise s u) H + 1 = credit G s H := by
  have h := credit_node (s := s) hu H (label s u+1) (row s u)
  have he : H - label s u = H - (label s u+1) + 1 := by omega
  unfold creditAt at h
  rw [hr,List.length_nil,he,add_mul,one_mul] at h
  unfold raise
  omega

theorem credit_enter (hu : u < G.l) (hz : m.1 → label s u = 0) :
    credit G (enter m s u) m.2 ≤ credit G s m.2 := by
  rw [enter]
  split
  · rename_i hm
    have h := credit_node (s := s) hu m.2 1 (rest s u)
    have hk := Nat.mul_le_mul_right ((row s u).length+1) (Nat.sub_le m.2 1)
    unfold creditAt at h
    rw [hz hm,Nat.sub_zero] at h
    unfold mark
    omega
  · exact le_rfl

theorem credit_retreat (hu : u < G.l) (hr : rest s u = [])
    (hl : m.1 = false → label s u < m.2) :
    credit G (retreat m s u) m.2 ≤ credit G s m.2 := by
  rw [retreat]
  split
  · exact le_rfl
  · rename_i hm
    exact (Nat.le_succ _).trans_eq (credit_raise hu hr (hl (by simpa using hm)))

end WM.HK
