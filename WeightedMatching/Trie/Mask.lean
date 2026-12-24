import WeightedMatching.Trie.Group
import WeightedMatching.Sequence

/-! Membership and difference using a constructed table. -/
namespace WM.Trie
open Machine Machine.Code
abbrev Mask := Bags ℕ
def mask (n : ℕ) (a : List ℕ) := group n id a
def member (n : ℕ) (t : Mask) (v : ℕ) := (bucket n t v).head?.isSome
def omitList (n : ℕ) (m : Mask) (l : List ℕ) := l.filter fun v => !member n m v
def difference (n : ℕ) (l a : List ℕ) := omitList n (mask n a) l

variable {n v : ℕ} {a b : List ℕ}

theorem member_mask (h : Fits n a) (hv : v < 2^n) :
    member n (mask n a) v ↔ v ∈ a := by
  have he : Bounded n id a := h
  rw [member,mask,bucket_group he hv]
  have hh : ∀ l : List ℕ, l.head?.isSome ↔ l ≠ [] := by intro l; cases l <;> simp
  rw [hh,segment]
  constructor
  · intro hn
    by_contra h
    apply hn
    exact List.filter_eq_nil_iff.mpr fun i hi => by
      simp only [id_eq,decide_eq_true_eq]; exact fun he => h (he ▸ hi)
  · intro hm he
    have : v ∈ a.filter (fun k => decide (id k = v)) := by simp [hm]
    rw [he] at this; contradiction

theorem omit_mem (ha : Fits n a) (hb : Fits n b) (v : ℕ) :
    v ∈ omitList n (mask n b) a ↔ v ∈ a ∧ v ∉ b := by
  simp only [omitList,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true]
  exact and_congr_right fun hv => not_congr (member_mask hb (ha v hv))

theorem omit_eq (ha : Fits n a) (hb : Fits n b) :
    (omitList n (mask n b) a).toFinset = a.toFinset \ b.toFinset := by
  ext v; simp [omit_mem ha hb]

theorem omit_of_sub (ha : Fits n a) (hb : Fits n b) :
    omitList n (mask n b) a = [] ↔ a.toFinset ⊆ b.toFinset := by
  constructor
  · intro h v hv
    by_contra hn
    have hh := (omit_mem ha hb v).mpr ⟨List.mem_toFinset.mp hv,fun he => hn (List.mem_toFinset.mpr he)⟩
    rw [h] at hh; contradiction
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨hm,hn⟩ := (omit_mem ha hb v).mp hv
    exact hn (List.mem_toFinset.mp (h (List.mem_toFinset.mpr hm)))

namespace P
def mask : Code ℝ (fun x : ℕ × List ℕ => Trie.mask x.1 x.2) := group arg
def member : Code ℝ (fun x : ℕ × Mask × ℕ => Trie.member x.1 x.2.1 x.2.2) :=
  (bucket.unary .head?).unary .present

def omitList : Code ℝ (fun x : (ℕ × Mask) × List ℕ => Trie.omitList x.1.1 x.1.2 x.2) :=
  arg.snd.filter (((arg.fst.fst.fst.pair (arg.fst.fst.snd.pair arg.snd)).seq member).unary .negB)

def difference : Code ℝ (fun x : ℕ × List ℕ × List ℕ => Trie.difference x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair ((arg.fst.pair arg.snd.snd).seq mask)).pair arg.snd.fst).seq omitList

theorem mask_time (n : ℕ) (a : List ℕ) :
    mask.time (n,a) ≤ (382*n+211)*a.length+9 := by
  have := group_time arg (c := 1) (by intro; exact le_rfl) n a
  unfold mask
  rw [show 382*n+211 = 382*n+210+1 by omega]; exact this

theorem member_time (n : ℕ) (t : Mask) (v : ℕ) :
    member.time (n,t,v) ≤ 151*n+50 := by
  have := bucket_time n t v
  unfold member; scalar_time; omega

theorem omit_time (n : ℕ) (t : Mask) (a : List ℕ) :
    omitList.time ((n,t),a) ≤ (151*n+125)*a.length+9 := by
  apply le_trans (filter_le _ _ _ (151*n+76) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro i _
    have := member_time n t i
    scalar_time; omega

theorem difference_time (n : ℕ) (a b : List ℕ) :
    difference.time (n,a,b) ≤ (382*n+211)*b.length+(151*n+125)*a.length+41 := by
  have := mask_time n b
  have := omit_time n (Trie.mask n b) a
  unfold difference; scalar_time; omega

end P
end WM.Trie
