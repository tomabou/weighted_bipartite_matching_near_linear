import WeightedMatching.Forest.Updates

/-! Enumerating the hits. A temporary root at the same persistent
forest is enough. The caller keeps the original root to read amounts.
Fuel may be an upper bound, but the cost uses the actual number of hits. -/
namespace WM.Forest
open Machine Machine.Code Finset
noncomputable section
abbrev Scan (h : ℕ) := SetUp h × List ℕ
abbrev Task (h : ℕ) := ℕ × ℕ × SetUp h
def Aligned (n : ℕ) (R : Raws) :=
  ∀ j<2^n, ∀ k a, R j=some (k,a) → j=k
def Records (n b h : ℕ) (U : Finset ℕ) (x : SetUp h) :=
  ∃ s R D, Rep n b h s R D x ∧ Aligned n R ∧ ∀ k, Eligible n b h R D k ↔ k ∈ U
def step {h : ℕ} (n : ℕ) (u : Scan h) : Scan h ⊕ List ℕ :=
  (peek u.1).elim (.inr u.2) fun k => .inl (reset n u.1 k none,k::u.2)
def run {h : ℕ} (u : Task h) := iterate (step u.1) (u.2.1+1) (u.2.2,[])
def collect {h : ℕ} (u : Task h) := (run u).elim (fun _ => []) id
def price (n b h : ℕ) := 2*bill n b h+100

variable {n b h i : ℕ} {x : SetUp h} {U : Finset ℕ} {R : Raws} {D : Table}

theorem Records.length (hx : Records n b h U x) : x.2.length=b^h := by
  obtain ⟨_,_,_,hr,_⟩ := hx; exact hr.length

theorem eligible_at (ha : Aligned n R) (D : Table) (j : ℕ) :
    Eligible n b h R D j ↔ j<2^n ∧ ∃ a, R j=some (j,a) ∧
       ∃ c ∈ colors b h, 0≤a+(D j c).mass := by
  constructor
  · rintro ⟨k,hk,a,he,hc⟩
    obtain rfl := ha k hk j a he
    exact ⟨hk,a,he,hc⟩
  · rintro ⟨hj,a,he,hc⟩; exact ⟨j,hj,a,he,hc⟩

theorem aligned_patch (ha : Aligned n R) (i : ℕ) : Aligned n (Wire.patch R i none) := by
  intro j hj k a he
  rw [Wire.patch] at he
  split at he
  · contradiction
  · exact ha j hj k a he

theorem Records.more (hx : Records n b h U x) (he : peek x=some i) :
    i ∈ U ∧ Records n b h (U.erase i) (reset n x i none) := by
  obtain ⟨s,R,D,hr,ha,hU⟩ := hx
  have hm := hr.some he
  have hi := ((eligible_at ha D i).mp hm).1
  have ht := aligned_patch ha i
  refine ⟨(hU i).mp hm,s,_,_,hr.reset hi none,ht,fun k => ?_⟩
  rw [eligible_at ht,mem_erase,← hU,eligible_at ha]
  by_cases hh : k=i
  · simp [hh,Wire.patch]
  · simp [hh,Wire.patch,clears]

theorem Records.stop (hx : Records n b h U x) (he : peek x=none) : U=∅ := by
  obtain ⟨_,_,_,hr,_,hU⟩ := hx
  exact eq_empty_of_forall_notMem fun k hk => hr.none he k ((hU k).mpr hk)

structure Running (n b h : ℕ) (U : Finset ℕ) (u : Scan h) : Prop where
  nodup : u.2.Nodup
  sub : u.2.toFinset ⊆ U
  remains : Records n b h (U \ u.2.toFinset) u.1

def rank (U : Finset ℕ) (u : Scan h) := U.card-u.2.length
def pay (U : Finset ℕ) (k : ℕ) (u : Scan h) := k*(rank U u+1)
def lists (U : Finset ℕ) (l : List ℕ) := l.Nodup ∧ l.toFinset=U

variable {u : Scan h}
theorem Running.more (hu : Running n b h U u) (he : peek u.1=some i) :
    let t : Scan h := (reset n u.1 i none,i::u.2)
    Running n b h U t ∧ rank U u=rank U t+1 := by
  obtain ⟨hi,hx⟩ := hu.remains.more he
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
  have hn' := List.nodup_cons.mpr (And.intro (mt List.mem_toFinset.mpr hn) hu.nodup)
  have hs : (i::u.2).toFinset ⊆ U := by
    rw [List.toFinset_cons]; exact insert_subset hm hu.sub
  refine ⟨⟨hn',hs,?_⟩,?_⟩
  · have hh : U \ (i::u.2).toFinset=(U \ u.2.toFinset).erase i := by ext; simp; tauto
    dsimp only; rw [hh]; exact hx
  · have hc := card_le_card hs
    rw [List.toFinset_card_of_nodup hn',List.length_cons] at hc
    simp only [rank,List.length_cons]; omega
theorem Running.stop (hu : Running n b h U u) (he : peek u.1=none) : lists U u.2 :=
  ⟨hu.nodup,Subset.antisymm hu.sub (sdiff_eq_empty_iff_subset.mp (hu.remains.stop he))⟩

namespace P
def step (h : ℕ) : Code ℝ (fun a : Task h × Scan h => Forest.step a.1.1 a.2) :=
  caseOpt (arg.snd.fst.seq (peek h)) arg.snd.snd.inr
    ((((arg.fst.fst.fst.pair (arg.fst.snd.fst.pair (arg.snd.pair (atom .none)))).seq
      (reset h)).pair (arg.snd.binary arg.fst.snd.snd .cons)).inl)
def run (h : ℕ) : Code ℝ (@Forest.run h) :=
  loop (arg.snd.fst.binary (atom .oneI) .plusI) (arg.snd.snd.pair (atom .nil)) (step h)
def collect (h : ℕ) : Code ℝ (@Forest.collect h) :=
  caseSum (run h) (atom .nil) arg.snd

theorem step_time (a : Task h) (hu : u.1.2.length=b^h) :
    (step h).time (a,u)+6 ≤ price a.1 b h := by
  have := peek_time hu a.1
  unfold step price bill; scalar_time
  cases Forest.peek u.1 with
  | none => simp only [Option.elim]; omega
  | some i =>
    have := reset_time hu a.1 i none
    simp only [Option.elim]; omega

theorem result (hx : Records n b h U x) {m : ℕ} (hm : U.card≤m) :
    lists U (Forest.collect (n,m,x)) ∧
    (collect h).time (n,m,x) ≤ price n b h*(U.card+1)+40 := by
  let k := price n b h
  have hz : Running n b h U (x,[]) := ⟨by simp,by simp,by simpa using hx⟩
  have hh (u : Scan h) (hu : Running n b h U u) :
      Continues (Running n b h U) (lists U) (rank U) (pay U k) (fun _ => 0) (fun _ => 0)
        u ((step h).time ((n,m,x),u)) (Forest.step n u) := by
    have ht : (step h).time ((n,m,x),u)+6≤k := step_time _ hu.remains.length
    rw [Forest.step]
    cases he : Forest.peek u.1 with
    | none =>
      refine ⟨hu.stop he,?_⟩
      rw [pay,Nat.mul_succ]; omega
    | some i =>
      obtain ⟨hr,heq⟩ := hu.more he
      refine ⟨hr,by omega,?_⟩
      rw [pay,pay,heq,Nat.mul_succ k (_+1)]; omega
  obtain ⟨l,he,hl,ht⟩ := loop_result (arg.snd.fst.binary (atom .oneI) .plusI)
    (arg.snd.snd.pair (atom .nil)) (step h) (n,m,x) (Running n b h U) (lists U)
    (rank U) (pay U k) (fun _ => 0) (fun _ => 0) hz (by simp [rank]; omega) hh
  change Forest.run (n,m,x)=.inr l at he
  refine ⟨by rw [Forest.collect,he]; exact hl,?_⟩
  change (run h).time (n,m,x)+0 ≤ _ at ht
  simp only [pay,rank,List.length_nil,Nat.sub_zero,k] at ht
  unfold collect; rw [time_caseSum,he]; simp only [Sum.elim]
  simp only [binary,arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps,time_pair] at *; omega
end P
end
end WM.Forest
