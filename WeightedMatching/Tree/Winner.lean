import WeightedMatching.Tree.Measure

namespace WM.Tree
open Scale
noncomputable section

abbrev Choice := Candidate ℝ
def Beats (x y : Choice) := y.2.1 * x.2.2 ≤ x.2.1 * y.2.2

theorem Beats.self (x : Choice) : Beats x x := le_rfl

theorem Beats.trans {a b c : Choice} (ha : 0 ≤ a.2.2) (hb : 0 < b.2.2) (hc : 0 ≤ c.2.2)
    (hab : Beats a b) (hbc : Beats b c) : Beats a c := by
  unfold Beats at *
  apply le_of_mul_le_mul_left _ hb
  linarith only [mul_le_mul_of_nonneg_left hab hc,mul_le_mul_of_nonneg_left hbc ha]

variable {ι : Type} [DecidableEq ι] {l : List ι} {A : Encoding ι} {g : Charges ℝ}

theorem valid_default (A : Encoding ι) (g : Charges ℝ) (l : List ι) :
    ValidCandidate A l g ([],0,1) := by
  refine ⟨charge_zero g,le_rfl,?_⟩
  simp [value_nil,norm,Ends.B]

theorem better_spec {a b : Choice} (ha : ValidCandidate A l g a)
    (hd : 0 < a.2.2) (hb : ValidCandidate A l g b) :
    ValidCandidate A l g (K.better a b) ∧ 0 < (K.better a b).2.2 ∧
    Beats (K.better a b) a ∧ (0 < b.2.2 → Beats (K.better a b) b) := by
  unfold K.better
  simp only [decide_eq_true_eq]
  split
  · rename_i h
    exact ⟨ha,hd,Beats.self _,fun h' => False.elim (h'.not_ge h)⟩
  · rename_i h
    split
    · rename_i h'
      exact ⟨ha,hd,Beats.self _, fun _ => h'⟩
    · rename_i h'
      exact ⟨hb,lt_of_not_ge h, le_of_not_ge h',fun _ => Beats.self _⟩

theorem winner_spec {cs : List Choice} (h : ∀ t ∈ cs, ValidCandidate A l g t) :
    ValidCandidate A l g (K.winner cs) ∧ 0 < (K.winner cs).2.2 ∧
      ∀ b ∈ cs, 0 < b.2.2 → Beats (K.winner cs) b := by
  induction cs using List.reverseRecOn with
  | nil => exact ⟨valid_default A g l,zero_lt_one, by simp⟩
  | append_singleton cs b ih =>
    obtain ⟨h0,h1,h2⟩ := ih (fun _ he => h _ (List.mem_append_left _ he))
    have hb := h b (by simp)
    obtain ⟨hv,hp,prev,cur⟩ := better_spec h0 h1 hb
    have he : K.winner (cs ++ [b]) = K.better (K.winner cs) b := by
      simp [K.winner,List.foldl_append]
    rw [he]
    refine ⟨hv,hp,?_⟩
    intro t ht hpos
    rcases List.mem_append.mp ht with ht|ht
    · exact Beats.trans hp.le h1 hpos.le prev (h2 t ht hpos)
    · obtain rfl := List.mem_singleton.mp ht
      exact cur hpos

theorem Represented.zero {D : Ends ι ℕ} {gain : Vec ℕ → ℝ}
    (hr : Represented D l.toFinset gain) (hp : ∀ e ∈ l, 0 < A.w e)
    {z : Vec ℕ} (hz : norm l.toFinset A.w (D.B z) ≤ 0) :
    gain z = 0 := by
  have hn : ∀ e ∈ l.toFinset, 0 ≤ A.w e * |D.B z e| :=
    fun e he => mul_nonneg (hp e (List.mem_toFinset.mp he)).le (abs_nonneg _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hn).mp
    (le_antisymm hz (Finset.sum_nonneg hn))
  obtain ⟨a,ha⟩ := hr
  rw [ha]
  apply Finset.sum_eq_zero
  intro e he
  have heq := abs_eq_zero.mp ((mul_eq_zero.mp (hzero e he)).resolve_left
    (hp e (List.mem_toFinset.mp he)).ne')
  simp [heq]

def tests (A : Encoding ι) (l : List ι) (g : Charges ℝ) : List Choice :=
  let I := A.input l g
  I.1.map fun e => K.assess I (K.build I.1 (K.keys I) (some (number e.1)))

def choice (A : Encoding ι) (l : List ι) (g : Charges ℝ) := K.winner (tests A l g)

theorem choice_spec (A : Encoding ι) (hn : l.Nodup) (g : Charges ℝ) :
    ValidCandidate A l g (choice A l g) ∧ 0 < (choice A l g).2.2 ∧
      ∀ b ∈ tests A l g, 0 < b.2.2 → Beats (choice A l g) b := by
  apply winner_spec
  intro t ht
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ht
  exact assess_valid A hn g _

theorem choice_best (hn : l.Nodup) (hu : A.UniqueKeys l)
    (hr : Represented A.ends l.toFinset (charge g)) (hp : ∀ e ∈ l, 0 < A.w e)
    (f : ι) (hf : f ∈ l) :
    (choice A l g).2.2 * |charge g (column A.ends l f)| ≤
    (choice A l g).2.1 * norm l.toFinset A.w (A.ends.B (column A.ends l f)) := by
  let I := A.input l g
  let b := K.assess I (K.build I.1 (K.keys I) (some (A.key f)))
  have he : b.2 = _ := assess_columns (keys_include A l g) hn hu g rfl hf
  have hmem : b ∈ tests A l g := List.mem_map.mpr ⟨A.arc f, List.mem_map_of_mem hf, rfl⟩
  obtain ⟨hc,_,hb⟩ := choice_spec A hn g
  by_cases hy : 0 < b.2.2
  · have hw := hb b hmem hy
    unfold Beats at hw
    rw [he] at hw
    rw [mul_comm]
    exact hw
  · have hle : norm l.toFinset A.w (A.ends.B (column A.ends l f)) ≤ 0 := by
      rw [he] at hy
      exact le_of_not_gt hy
    rw [hr.zero hp hle,abs_zero,mul_zero]
    exact mul_nonneg hc.nonneg (norm_nonneg (fun _ h => (hp _ (List.mem_toFinset.mp h)).le) _)

end
end WM.Tree
