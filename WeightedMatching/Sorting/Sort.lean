import Mathlib.Tactic.Ring
import WeightedMatching.Sorting.Pass

/-! Iterative mergesort. The caller supplies a bit bound on the input
length. Soundness and the bound use the same loop. -/
namespace WM.Sorting
open Machine Machine.Code
variable {A W : Type} (s : A → A → Bool)
def singles (l : List A) := l.map (fun a => [a])

def sort (n : ℕ) (l : List A) := ((pass s)^[n] (singles l)).head?.getD []

structure Compare (s : A → A → Bool) : Prop where
  trans : ∀ a b c, s a b → s b c → s a c
  total : ∀ a b, (s a b || s b a) = true

def ordered (l : Runs A) := ∀ r ∈ l, List.Pairwise (fun a b => s a b = true) r

theorem perm (l : Runs A) : (pass s l).flatten.Perm l.flatten := by
  induction l using pass.induct with
  | case1 => simp [pass]
  | case2 => simp [pass]
  | case3 a b l ih =>
    rw [pass,List.flatten_cons,List.flatten_cons,List.flatten_cons,← List.append_assoc]
    exact (List.merge_perm_append s).append ih

theorem sorted (hs : Compare s) (l : Runs A) (h : ordered s l) : ordered s (pass s l) := by
  induction l using pass.induct with
  | case1 => rwa [pass]
  | case2 => rwa [pass]
  | case3 a b l ih =>
    intro r hr
    rw [pass] at hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact List.sorted_merge hs.trans hs.total a b (h _ (by simp)) (h _ (by simp))
    · exact ih (fun _ ha => h _ (by simp [ha])) r hr

theorem initial (l : List A) : (singles l).flatten = l ∧ ordered s (singles l) := by
  constructor
  · induction l with
    | nil => rfl
    | cons a l ih => simp [singles] at *; assumption
  · intro r hr
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
    simp

theorem sorted_runs (hs : Compare s) (n : ℕ) (l : Runs A) (h : ordered s l)
    (hn : l.length ≤ 2^n) :
    let r := ((pass s)^[n] l).head?.getD []
    r.Perm l.flatten ∧ r.Pairwise (fun a b => s a b = true) := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons a l =>
      have : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons,pow_zero] at hn; omega)
      subst l
      simpa using h a (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hp,ho⟩ := ih _ (sorted s hs _ h)
      (by rw [halve]; rw [pow_succ] at hn; omega)
    exact ⟨hp.trans (perm s l),ho⟩

theorem spec (hs : Compare s) {n : ℕ} {l : List A} (hn : l.length ≤ 2^n) :
    (sort s n l).Perm l ∧ (sort s n l).Pairwise (fun a b => s a b = true) := by
  simpa only [sort,(initial s l).1] using
    sorted_runs s hs n (singles l) (initial s l).2 (by simpa [singles])

variable {s} [Zero W] [One W] [Mul W] [Div W] [Add W] [Sub W] [LinearOrder W]
variable (cmp : Code W (fun x : A × A => s x.1 x.2))

def program : Code W (fun x : ℕ × List A => sort s x.1 x.2) :=
  ((times arg.fst (arg.snd.map (arg.snd.binary (atom .nil) .cons))
    (arg.snd.seq (passCode cmp))).unary .head?).binary (atom .nil) .getD

theorem time {k : ℕ} (h : ∀ x, cmp.time x ≤ k) (n : ℕ) (l : List A) :
    (program cmp).time (n,l) ≤ (350+k)*(n+1)*(l.length+1) := by
  unfold program
  rw [binary,time_seq,time_pair,unary,time_seq]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (times_inv _ _ _ _ (fun t => t.flatten.length = l.length ∧ t.length ≤ l.length)
      ((245+k)*l.length+54) ⟨congrArg List.length (initial s l).1,by simp⟩ ?_) _) _) _) _) _) _)
  · have hm := map_le (W := W) (l := fun x : ℕ × List A => x.2) arg.snd
      (b := fun x => [x.2]) (arg.snd.binary (atom .nil) .cons) (n,l) 7 (by intros; scalar_time; omega)
    simp only [arg,fst,snd,time_atom,WM.Machine.Op.steps,time_seq] at hm ⊢
    ring_nf at hm ⊢
    omega
  · intro a ha
    dsimp only at ha ⊢
    have ht := pass_le cmp h a
    rw [ha.1] at ht
    refine ⟨?_,(perm s a).length_eq.trans ha.1,?_⟩
    · scalar_time
      simp only [Nat.add_mul] at ht ⊢
      omega
    · rw [halve]
      omega

theorem byKey {K : Type} [LinearOrder K] (f : A → K) :
    Compare fun a b => decide (f a ≤ f b) where
  trans := by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans
  total := by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => le_total _ _

end WM.Sorting
