import WeightedMatching.Trie.Programs

/-! Priority queues with explicit change of priority and deletion. The
selection rule keeps the left result on equal priorities. -/
namespace WM.Trie
open Machine Machine.Code

variable {A B : Type} [LinearOrder B] {cmp : A × A → Bool} {score : A → B}

def better (cmp : A × A → Bool) : Join A := fun x =>
  x.1.elim x.2 (fun a => x.2.elim (some a) fun b => if cmp (a,b) then some a else some b)

theorem select_mem (x y : Option A) (cmp : A × A → Bool) :
    better cmp (x,y) = x ∨ better cmp (x,y) = y := by
  cases x <;> cases y <;> simp only [better,Option.elim] <;> try tauto
  split <;> tauto

theorem select_left (hc : ∀ a b, cmp (a,b) ↔ score b ≤ score a)
    (a : A) (y : Option A) :
    ∃ b, better cmp (some a,y) = some b ∧ score a ≤ score b := by
  cases y with
  | none => exact ⟨a,rfl,le_rfl⟩
  | some b =>
    simp only [better,Option.elim]
    split
    · exact ⟨a,rfl,le_rfl⟩
    · exact ⟨b,rfl,le_of_not_ge (mt (hc a b).mpr (by assumption))⟩

theorem select_right (hc : ∀ a b, cmp (a,b) ↔ score b ≤ score a)
    (x : Option A) (a : A) :
    ∃ b, better cmp (x,some a) = some b ∧ score a ≤ score b := by
  cases x with
  | none => exact ⟨a,rfl,le_rfl⟩
  | some b =>
    simp only [better,Option.elim]
    split
    · exact ⟨b,rfl,(hc b a).mp (by assumption)⟩
    · exact ⟨a,rfl,le_rfl⟩

variable {n i : ℕ} {t : T A} {a : A}

theorem Built.mem {f : Join A} (h : Built f n t)
    (hf : ∀ x y, f (x,y) = x ∨ f (x,y) = y) (ha : summary t = some a) :
    ∃ i < 2^n, get n t i = some a := by
  induction n generalizing t with
  | zero => exact ⟨0,by decide,ha⟩
  | succ n ih =>
    rw [Built] at h
    rw [h.1] at ha
    rcases hf (summary (left t)) (summary (right t)) with hl | hr
    · obtain ⟨i,hi,he⟩ := ih h.2.1 (hl.symm.trans ha)
      refine ⟨2*i,by rw [pow_succ]; omega,?_⟩
      rw [get,if_pos (show even (2*i) by simp only [even,decide_eq_true_eq]; omega),
        show 2*i/2 = i by omega,he]
    · obtain ⟨i,hi,he⟩ := ih h.2.2 (hr.symm.trans ha)
      refine ⟨2*i+1,by rw [pow_succ]; omega,?_⟩
      rw [get,if_neg (show ¬even (2*i+1) by simp only [even,decide_eq_true_eq]; omega),
        show (2*i+1)/2 = i by omega,he]

theorem Built.optimal (h : Built (better cmp) n t)
    (hc : ∀ a b, cmp (a,b) ↔ score b ≤ score a) (ha : get n t i = some a) :
    ∃ b, summary t = some b ∧ score a ≤ score b := by
  induction n generalizing i t with
  | zero => exact ⟨a,ha,le_rfl⟩
  | succ n ih =>
    rw [Built] at h
    rw [h.1]
    rw [get] at ha
    split at ha
    · obtain ⟨b,hb,hle⟩ := ih h.2.1 ha
      obtain ⟨c,hc,hbc⟩ := select_left hc b (summary (right t))
      exact ⟨c,by rw [hb,hc],hle.trans hbc⟩
    · obtain ⟨b,hb,hle⟩ := ih h.2.2 ha
      obtain ⟨c,hc,hbc⟩ := select_right hc (summary (left t)) b
      exact ⟨c,by rw [hb,hc],hle.trans hbc⟩

namespace P

variable {W : Type} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]

def better (p : Code W cmp) : Code W (Trie.better cmp) :=
  caseOpt arg.fst arg.snd (caseOpt arg.fst.snd (arg.snd.unary .some)
    (branch ((arg.fst.snd.pair arg.snd).seq p) (arg.fst.snd.unary .some) (arg.snd.unary .some)))

theorem better_time (p : Code W cmp) {k : ℕ} (hp : ∀ x, p.time x ≤ k)
    (x : Option A × Option A) : (better p).time x ≤ k+35 := by
  unfold better
  scalar_time
  cases x.1 <;> cases x.2 <;> simp only [Option.elim] <;> try omega
  rename_i a b
  have := hp (a,b)
  split <;> omega

theorem replace_time (p : Code W cmp) {k : ℕ} (hp : ∀ x, p.time x ≤ k)
    (n i : ℕ) (t : T A) (a : Option A) :
    (set (better p)).time (n,t,i,a) ≤ (k+255)*n+65 :=
  set_time _ (better_time p hp) _ _ _ _

end P
end WM.Trie
