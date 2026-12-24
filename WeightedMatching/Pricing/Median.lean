import WeightedMatching.Shard.Theorem
import WeightedMatching.Circulation.Time
import WeightedMatching.Protect.Theorem

/-! Middle order statistic of a list with repetitions. The same entry
works for every reference value and every clipping threshold. -/
namespace WM.Pricing
open Machine Machine.Code Expansion
noncomputable section

def compare (x y : ℝ) := decide (x ≤ y)
def middle (n : ℕ) (l : List ℝ) := ((Sorting.sort compare n l).drop (l.length/2)).head?.getD 0
def distance (l : List ℝ) (t c : ℝ) := (l.map fun x => rho t (x-c)).sum

theorem sorted {n : ℕ} {l : List ℝ} (h : l.length ≤ 2^n) :
    (Sorting.sort compare n l).Perm l ∧ (Sorting.sort compare n l).Pairwise (· ≤ ·) := by
  have hc : Sorting.Compare compare := by
    constructor
    · intro x y z h1 h2; exact decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2))
    · intro a b; simp [compare,le_total]
  simpa only [compare,decide_eq_true_eq] using Sorting.spec _ hc h

variable {n : ℕ} {l : List ℝ} {t a b c : ℝ}

theorem distance_nn (ht : 0 ≤ t) (l : List ℝ) (c : ℝ) : 0 ≤ distance l t c :=
  List.sum_nonneg fun _ hv => by obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv; exact rho_nonneg ht _

theorem distance_ge (h : ∀ x ∈ l, |a-c| ≤ |x-c|) :
    (l.length : ℝ)*rho t (a-c) ≤ distance l t c := by
  have hh : (l.map fun _ => rho t (a-c)).sum ≤ distance l t c :=
    List.sum_le_sum fun x hx => min_le_min le_rfl (h x hx)
  simpa [List.sum_replicate,nsmul_eq_mul] using hh

theorem middle_bound (h : l.length ≤ 2^n) (ht : 0 ≤ t) (c : ℝ) :
    (l.length:ℝ)*rho t (middle n l-c) ≤ 2*distance l t c := by
  by_cases hn : l=[] 
  · simp [hn,distance]
  obtain ⟨hp,hs⟩ := sorted h
  let u := Sorting.sort compare n l
  let k := l.length/2
  have hu : u.length = l.length := hp.length_eq
  have hl : 0 < l.length := List.length_pos_iff.mpr hn
  have he : 0 < (u.drop k).length := by rw [List.length_drop,hu]; unfold k; omega
  obtain ⟨a,r,hr⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp he)
  let q := u.take k
  have hh : u = q ++ a::r := by rw [← hr]; exact (List.take_append_drop _ _).symm
  have hm : middle n l = a := by change (u.drop k).head?.getD 0 = _; rw [hr]; rfl
  have hx : q.length = l.length/2 := by rw [show q = u.take k from rfl,List.length_take,hu,min_eq_left (by unfold k; omega)]
  have hd : distance l t c = distance q t c + rho t (a-c) + distance r t c := by
    have he : distance l t c = distance u t c := (hp.map _).sum_eq.symm
    rw [he,hh]; simp [distance,add_assoc]
  change u.Pairwise (· ≤ ·) at hs
  rw [hh,List.pairwise_append] at hs
  have hq := distance_nn ht q c
  have hv := distance_nn ht r c
  have hz := rho_nonneg ht (a-c)
  rw [hm]
  rcases le_total a c with hc|hc
  · have h1 : ∀ x ∈ q, |a-c| ≤ |x-c| := by
      intro x hx
      have hx' := hs.2.2 x hx a List.mem_cons_self
      rw [abs_of_nonpos (sub_nonpos.mpr hc),abs_of_nonpos (sub_nonpos.mpr (hx'.trans hc))]
      linarith
    have h2 : (l.length:ℝ) ≤ 2*((q.length:ℝ)+1) := by exact_mod_cast (show l.length ≤ 2*(q.length+1) by omega)
    linarith [distance_ge (t := t) h1,mul_le_mul_of_nonneg_right h2 hz]
  · have h1 : ∀ x ∈ r, |a-c| ≤ |x-c| := by
      intro x hx
      have hx' := (List.pairwise_cons.mp hs.2.1).1 x hx
      rw [abs_of_nonneg (sub_nonneg.mpr hc),abs_of_nonneg (sub_nonneg.mpr (hc.trans hx'))]
      linarith
    rw [hh,List.length_append,List.length_cons] at hu
    have h2 : (l.length:ℝ) ≤ 2*((r.length:ℝ)+1) := by exact_mod_cast (show l.length ≤ 2*(r.length+1) by omega)
    linarith [distance_ge (t := t) h1,mul_le_mul_of_nonneg_right h2 hz]

namespace P
def middle : Code ℝ (fun x : ℕ × List ℝ => Pricing.middle x.1 x.2) :=
  ((((arg.snd.len.binary (nat 2) .divI).pair (Sorting.program (s := Pricing.compare) (atom .le))).seq
    splitAt).snd.unary .head?).binary (atom .zero) .getD

theorem middle_time (h : l.length ≤ 2^n) : middle.time (n,l) ≤ 550*(n+1)*(l.length+1) := by
  have ht := Sorting.time (s := Pricing.compare) (W := ℝ) (atom .le) (k := 1) (by intro; exact le_rfl) n l
  have hs := splitAt_time (W := ℝ) (l.length/2) (Sorting.sort compare n l)
  rw [(sorted h).1.length_eq] at hs
  have hh := len_le (W := ℝ) arg.snd (n,l)
  unfold middle; scalar_time; rw [nat_time]; simp only [arg,snd,time_atom,WM.Machine.Op.steps,time_seq] at hh
  ring_nf at *; omega
end P

end
end WM.Pricing
