import WeightedMatching.Tree.Table

namespace WM.Tree
open Scale
noncomputable section

def charge (g : Charges ℝ) (p : Vec ℕ) : ℝ := (g.map (fun z => z.2 * p z.1)).sum

theorem evaluate_eq (t : Records ℝ) (g : Charges ℝ) : K.evaluate g t = charge g (K.val t) := by
  simp only [K.evaluate,charge,List.sum_eq_foldl,List.foldl_map]

theorem charge_neg (g : Charges ℝ) (p : Vec ℕ) :
    charge g (fun i => -p i) = -charge g p := by
  unfold charge
  induction g with
  | nil => simp
  | cons z g ih => simp only [mul_neg] at ih; simp only [List.map_cons,List.sum_cons,mul_neg,ih,neg_add]

theorem value_negate (t : Records ℝ) : K.val (K.negate t) = fun i => - K.val t i := by
  funext i
  induction t using List.reverseRecOn with
  | nil => simp [K.val,K.lookup,K.negate]
  | append_singleton t r ih =>
    simp only [K.val,K.negate,K.lookup] at *
    simp only [List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,List.foldl_nil]
    by_cases h : r.1 = i
    · simp [h]
    · simpa only [decide_eq_true_eq, if_neg h] using ih

theorem value_nil : K.val ([] : Records ℝ) = fun _ => 0 := rfl

theorem charge_zero (g : Charges ℝ) : charge g (fun _ => 0) = 0 := by simp [charge]

theorem charge_store (p : Vec ℕ) (a : ℕ → ℕ) (l : List (Arc ℝ)) (g : Charges ℝ) :
    charge g (K.val (store (K.keys (l,g)) a p)) = charge g p := by
  unfold charge
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  rw [lookup_value ((keys_spec _ _).mpr (Or.inl (List.mem_map_of_mem hz)))]

theorem mag_abs (x : ℝ) : K.mag x = |x| := by
  rcases le_or_gt 0 x with h|h
  · simp [K.mag,h,abs_of_nonneg h]
  · simp [K.mag,h.not_ge,abs_of_neg h]

variable {ι : Type} [DecidableEq ι] {l : List ι} {A : Encoding ι}
variable {vs : List ℕ}

theorem measure_eq (A : Encoding ι) (hn : l.Nodup) (t : Records ℝ) (b : Bool) :
    K.measure (l.map A.arc) t b =
      norm l.toFinset A.w (fun e => (if b then A.c e else 0) - A.ends.B (K.val t) e) := by
  unfold K.measure norm
  rw [List.sum_toFinset _ hn, List.sum_eq_foldl, List.foldl_map, List.foldl_map]
  simp only [Encoding.arc,wt,K.dropAt,src,dst,mag_abs,Ends.B]

theorem measure_dir (A : Encoding ι) (hn : l.Nodup) (t : Records ℝ) :
    K.measure (l.map A.arc) t false = norm l.toFinset A.w (A.ends.B (K.val t)) := by
  rw [measure_eq A hn]
  simp [norm]

omit [DecidableEq ι] in
theorem val_store_B (h : A.Includes vs l) (a : ℕ → ℕ) (p : Vec ℕ) {e : ι} (he : e ∈ l) :
    A.ends.B (K.val (store vs a p)) e = A.ends.B p e := by
  rw [Ends.B,Ends.B,lookup_value (h e he).1,lookup_value (h e he).2]

theorem norm_store (h : A.Includes vs l) (a : ℕ → ℕ) (p : Vec ℕ) :
    norm l.toFinset A.w (A.ends.B (K.val (store vs a p))) =
      norm l.toFinset A.w (A.ends.B p) :=
  Finset.sum_congr rfl (fun _ he => by rw [val_store_B h _ _ (List.mem_toFinset.mp he)])

theorem norm_neg (A : Encoding ι) (l : List ι) (p : Vec ℕ) :
    norm l.toFinset A.w (A.ends.B (fun i => -p i)) = norm l.toFinset A.w (A.ends.B p) := by
  apply Finset.sum_congr rfl
  intro e _
  simp only [Ends.B, neg_sub_neg]
  rw [abs_sub_comm]

/-- The actual signed table matches its advertised gain and denominator. -/
structure ValidCandidate (A : Encoding ι) (l : List ι) (g : Charges ℝ)
    (b : Candidate ℝ) : Prop where
  gain : charge g (K.val b.1) = b.2.1
  nonneg : 0 ≤ b.2.1
  mass : norm l.toFinset A.w (A.ends.B (K.val b.1)) ≤ b.2.2

theorem assess_valid (A : Encoding ι) (hn : l.Nodup) (g : Charges ℝ) (t : Records ℝ) :
    ValidCandidate A l g (K.assess (A.input l g) t) := by
  unfold K.assess Encoding.input
  simp only [K.orient,evaluate_eq,measure_dir A hn,decide_eq_true_eq]
  split
  · exact ⟨rfl, by assumption, le_rfl⟩
  · rename_i hh
    refine ⟨?_,by dsimp; linarith,?_⟩
    · simp only [value_negate,charge_neg,zero_sub]
    · simp only [value_negate,norm_neg,le_refl]

theorem assess_columns (h : A.Includes vs l) (hn : l.Nodup) (hu : A.UniqueKeys l)
    (g : Charges ℝ) (hk : vs = K.keys (A.input l g)) {f : ι} (hf : f ∈ l) :
    (K.assess (A.input l g) (K.build (l.map A.arc) vs (some (A.key f)))).2 =
      (|charge g (column A.ends l f)|, norm l.toFinset A.w (A.ends.B (column A.ends l f))) := by
  subst vs
  rw [cut_store h hu hf]
  unfold Encoding.input at h
  simp only [K.assess, Encoding.input, K.orient, evaluate_eq, measure_dir A hn,
    charge_store, norm_store h, decide_eq_true_eq]
  split
  · rename_i hh
    rw [abs_of_nonneg hh]
  · rename_i hh
    rw [abs_of_neg (lt_of_not_ge hh)]
    simp only [zero_sub]

end
end WM.Tree
