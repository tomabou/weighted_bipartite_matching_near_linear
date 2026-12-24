import WeightedMatching.Circulation.Step

/-! Digit induction. Intermediate optimality is certified by feasibility
of the scalar prices on every residual arc. -/
namespace WM.Circ
open Machine
noncomputable section

variable {n j : ℕ} {E : G} {s : State ℝ} {B : I → ℕ}

theorem Correct.zero (n : ℕ) (E : G) : Correct n E (.empty,.empty) (fun _ => 0) := by
  constructor
  · intro e _
    simp [total,caps,Trie.lookup]
  · intro z
    simp [flux,Scale.dot,amount,caps,Trie.lookup]
  · intro a _ hh
    simp [left,caps,Trie.lookup] at hh

theorem Correct.double (h : Fit n E) (hc : Correct n E s B) :
    Correct n E (Circ.double n E s.1,s.2) (fun e => 2*B e) := by
  constructor
  · intro e he
    have hh := hc.cap _ he
    unfold total at *
    rw [caps_double h he]
    omega
  · intro z
    rw [flux_double h,hc.balance,mul_zero]
  · intro b hb hl
    simp only [left,caps_double h hb] at hl
    apply hc.dual b hb
    unfold left
    split at hl <;> rename_i h' <;> simp [h'] <;> omega

theorem Correct.grow (h : Fit n E) (hc : Correct n E s B) (e : I) (he : e ∈ E) :
    Correct n E (raise n E s e) (fun f => B f + if f = e then 1 else 0) := by
  have hr := raised h he hc.dual
  refine ⟨fun f hf => ?_,fun z => (hr.balance z).trans (hc.balance z),hr.dual⟩
  rw [hr.cap f hf,hc.cap f hf]
  simp only [orient]
  split <;> omega

def update (n : ℕ) (E : G) (j : ℕ) (s : State ℝ) (e : I) : State ℝ :=
  if digit j e.2 then raise n E s e else s

theorem Correct.batch (h : Fit n E) (hc : Correct n E s B) (j : ℕ) {S : G}
    (hs : S ⊆ E) (hn : S.Nodup) :
    Correct n E (S.foldl (update n E j) s)
      (fun f => B f + if f ∈ S ∧ digit j f.2 then 1 else 0) := by
  induction S using List.reverseRecOn with
  | nil => simpa using hc
  | append_singleton S e ih =>
    have hs' : S ⊆ E := fun _ hz => hs (List.mem_append_left _ hz)
    have he := hs (by simp : e ∈ S ++ [e])
    have hnot : e ∉ S := fun h => (List.nodup_append.mp hn).2.2 e h e (by simp) rfl
    have hi := ih hs' (List.nodup_append.mp hn).1
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,update]
    split
    · rename_i hd
      have hu := hi.grow h e he
      convert hu using 1
      funext f
      by_cases heq : f = e
      · subst f; simp [hd,hnot]
      · simp [heq]
    · rename_i hd
      convert hi using 1
      funext f
      by_cases heq : f = e
      · subst f; simp [hd]
      · simp [heq]

theorem digit_step (b j : ℕ) :
    2 * (b / (2*j)) + (if digit j b then 1 else 0) = b/j := by
  rw [Nat.mul_comm 2 j,← Nat.div_div_eq_div_mul,digit]
  simp only [decide_eq_true_eq]
  split <;> omega

def scale (j : ℕ) (e : I) := e.2/j

theorem Correct.tick (h : Fit n E) (hc : Correct n E s (scale (2*j))) :
    (Circ.tick n E (2*j,s)).1 = j ∧
      Correct n E (Circ.tick n E (2*j,s)).2 (scale j) := by
  have hu := (hc.double h).batch h j (S := E) (by intro _ he; exact he) h.nodup
  have hj : 2*j/2=j := by omega
  unfold Circ.tick
  rw [hj]
  refine ⟨rfl,fun e he => ?_,hu.balance,hu.dual⟩
  have hh := hu.cap e he
  simp only [scale,he,true_and,digit_step] at hh
  exact hh

theorem Correct.all (h : Fit n E) (hc : Correct n E s (scale (2^j))) :
    Correct n E ((Circ.tick n E)^[j] (2^j,s)).2 (scale 1) := by
  induction j generalizing s with
  | zero => exact hc
  | succ j ih =>
    rw [pow_succ'] at hc
    obtain ⟨he,hu⟩ := hc.tick h
    rw [pow_succ',Function.iterate_succ_apply,
      ← Prod.eta (Circ.tick n E (2*2^j,s)),he]
    exact ih hu

theorem run_correct (h : Fit n E) : Correct n E (run n E) Prod.snd := by
  have h0 := Correct.zero n E
  have hc : Correct n E (.empty,.empty) (scale (2^n)) := by
    refine ⟨fun e he => ?_,h0.balance,h0.dual⟩
    rw [scale,Nat.div_eq_of_lt (h.small _ he).2.2.2]
    exact h0.cap _ he
  rw [← show scale 1 = Prod.snd by funext e; simp [scale]]
  exact hc.all h

end
end WM.Circ
