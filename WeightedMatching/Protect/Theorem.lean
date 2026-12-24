import WeightedMatching.Protect.Time

/-! Lemma A with the unit graph routine of Lemma C as an explicit
program argument. Costs are measured by the evaluator of the composite
program, including every invocation of that routine. -/
namespace WM.Protect
open Scale Robust Lift Expansion Machine Machine.Code Trie Tree
noncomputable section
variable {ι : Type} [DecidableEq ι] {G : Net ι ℕ} {l : List ι} {vs : VS}
  {n L N k A C : ℕ} {F : UnitPrice} {p : Code ℝ F}

def bound (n L N k C : ℕ) := 570000*(L+1)*P.unitCost n L N k C

theorem solve_time (h : Data G l vs n L N k) (key : ι → ℕ) (hu : UnitBound p n L A C) :
    (P.solve p).time (job G l vs key n L N k A) ≤ bound n L N k C := by
  let x := job G l vs key n L N k A
  let r := firstPass F x
  let s := (x.1,x.2.1,r.2.2)
  let m := r.2.1.length
  have hh : (P.select p).time (s,m) ≤ 560000*(L+1)*P.unitCost n L N k C ∧ m ≤ N := by
    obtain ⟨a,b,hs,ha,hb⟩ := first_correct h key hu
    have ht := P.select_time h hs key hu (by rw [hb]) m
    have hl := hs.perm.length_eq
    rw [List.length_append] at hl
    have hc := h.cover
    constructor
    · dsimp only [s,r,x]; rw [hb]; exact ht
    · dsimp only [m,r,x]; rw [ha,List.length_map]; omega
  obtain ⟨ht,hm⟩ := hh
  have hp := (P.firstPass_time h key hu).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (P.le_size N k) 1))
  rw [Nat.mul_assoc] at hp
  change _ ≤ 1100*P.charge n C N k at hp
  have hu' := P.result_time r (select F s m)
  have hl := len_le (W := ℝ) (l := fun z : Job × FirstOut => z.2.2.1) arg.snd.snd.fst (x,r)
  have hN := (P.params_le h C).1
  have hc := P.charge_pos n C N k
  have ht' := P.charge_le n L N k C
  have hu'' : P.unitCost n L N k C ≤ (L+1)*P.unitCost n L N k C := Nat.le_mul_of_pos_left _ (by omega)
  unfold P.solve bound
  scalar_time
  simp only [s,x,m,r,arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps] at ht hm hu' hl
  rw [Nat.mul_assoc 570000]
  rw [Nat.mul_assoc 560000] at ht
  omega

theorem size_bound (hk : k ≤ N) (hp : 0 < k) : (size N k + 1)*k ≤ 3*N^2 := by
  have hs := Nat.div_mul_le_self N k
  have := hp.trans_le hk
  have h₀ : N ≤ N^2 := Nat.le_self_pow (by decide) N
  calc
    _ = N*(N/k*k+k)+k := by unfold size; ring
    _ ≤ N*(N+N)+N := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hs hk)) hk
    _ ≤ 3*N^2 := by nlinarith

/-- §6. The cost inequality is written after multiplication by the
positive deletion budget k, so it requires no rounding operation. -/
theorem protect (h : Data G l vs n L N k) (key : ι → ℕ)
    (hu : UnitBound p n L A C) (ha : 0 < A) :
    let r := (P.solve p).run (job G l vs key n L N k A)
    Valid G key k A L n r.val ∧
      r.time*k ≤ 1710000*(L+1)^2*(n+C+1)*N^2 := by
  dsimp only
  rw [Code.value]
  refine ⟨solve_correct h key hu ha,?_⟩
  apply (Nat.mul_le_mul_right k (solve_time h key hu)).trans
  calc
    _ = 570000*(L+1)^2*(n+C+1)*((size N k+1)*k) := by
      unfold bound P.unitCost P.charge; ring
    _ ≤ 570000*(L+1)^2*(n+C+1)*(3*N^2) :=
      Nat.mul_le_mul_left _ (size_bound h.small h.budget)
    _ = _ := by ring

end
end WM.Protect
