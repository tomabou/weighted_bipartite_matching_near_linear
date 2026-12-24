import WeightedMatching.Cable.Waves
namespace WM.Cable
open Atlas (Chart net)
open Layer (SetE Arc)
open Scale (Vec)
open Finset Batch Lift
open Canopy (Stack)
open Priority (Bid Queue)
noncomputable section
def fire (d : ℕ) (a : Bid) (t : ℝ) : Wave :=
  (d+1,cur a.1,Oracle.sign a)::
    (if decide (t≤0) then [] else [(d+1,held a.1,0-Oracle.sign a)])
def choose (n h d : ℕ) (z : Stack) (l : Wave) (o : Option Bid) : Wave :=
  o.elim l fun a => fire d a (Node.cap (Node.inspect n h z a.1).1)
def combine (n h d : ℕ) (r : ℝ) (z : Stack) (x : Output) (o : Option Bid) : Output :=
  (Oracle.answer d r x.1 o,(d+1,fixed,1)::x.2.1,choose n h d z x.2.2 o)
def query (n h d : ℕ) (r : ℝ) (z : Stack) (t : Queue) (x : Output) :=
  combine n h d r z x (Oracle.pick t x.1)

variable {C : Chart} {F : SetE} {b : Vec ℕ} {r χ A : ℝ} {s : Scene} {z : Stack} {t : Queue}
  {a : Bid} {o : Option Bid} {x : Output} {q : Oracle.Q} {w d m : ℕ}
theorem Wired.small {y : Board} (h : Wired C F b y) : Small (width C.h) y := by
  intro i; by_cases he : EmptyAt (C.a.H ∪ F) i
  · rw [h.2 _ he]; exact Nat.zero_le _
  simp only [EmptyAt,not_forall,not_not] at he
  obtain ⟨e,he,rfl⟩ := he
  rw [h.1 e he,edge]; split
  · exact (length_line ..).le
  · exact Nat.le_add_left 1 _
theorem fire_legal (hw : room w C.n) (hr : C.top<2^Atlas.next C.n) (hd : d<m)
    (hu : a.1 ∈ C.nodes) (t : ℝ) : Legal w d m (fire d a t) := by
  have hi := (mem_range.mp hu).trans hr
  apply Legal.cons _ (Nat.le_succ _) hd (hw.cur_lt hi)
  split
  · exact legal_nil w d m
  · exact (legal_nil w d m).cons (Nat.le_succ _) hd (hw.held_lt hi)
theorem fire_decode (s : Scene) (b d : ℕ) (a : Bid) (t : ℝ) :
    decode b (d+1) s (fire d a t)=relay a.1 (Oracle.sign a) t := by
  simp only [fire,relay,decide_eq_true_eq,decode_cons,here]
  split
  · next hh => rw [if_neg (not_lt.mpr hh)]; rfl
  · next hh => rw [if_pos (lt_of_not_ge hh),decode_cons,here,decode_nil,add_zero]
theorem query_length (n h d : ℕ) (r : ℝ) (z : Stack) (t : Queue) (x : Output) :
    length (query n h d r z t x) ≤ length x+3 := by
  simp only [query,combine,length,choose,List.length_cons]
  cases Oracle.pick t x.1 with
  | none => simp only [Option.elim]; omega
  | some a =>
    simp only [Option.elim,fire,List.length_cons]; split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem deliver (hk : Oracle.Model C F b r χ A) (hy : Wired C F b (s d))
    (hz : Node.Snapshot C z) (hw : room w C.n) (hr : C.top<2^Atlas.next C.n) (hd : d<m)
    (hc : Delivers (width C.h) w (d+1) m s (C.children F b) q x)
    (ho : Oracle.Selected C x.1 o) :
    Delivers (width C.h) w d m s (C.a.H ∪ F) (Oracle.result (C.diagram F b r) q o)
      (combine C.n C.h d r z x o) := by
  have hp : Legal w d m ((d+1,fixed,1)::x.2.1) :=
    hc.first.lower.cons (Nat.le_succ _) hd hw.fixed_lt
  have ht : Price (C.a.H ∪ F) (Oracle.result (C.diagram F b r) q o)
      (decode (width C.h) d s ((d+1,fixed,1)::x.2.1)) := by
    have h1 : Legal w (d+1) m ((d+1,fixed,1)::x.2.1) := hc.first.cons le_rfl hd hw.fixed_lt
    rw [decode_up _ s h1,decode_cons,here,transmit_eq hy.small]
    · exact lift_price hk hy hc.price _
    · rw [Pi.add_apply,hc.price.1.zero,add_zero]; simp [impulse,fixed]
  cases o with
  | none =>
    refine ⟨hp,hc.second.lower,ht,?_⟩
    change Cut _ _ (decode _ _ _ x.2.2)
    rw [decode_up _ s hc.second,transmit_eq hy.small hc.cut.1.zero]; exact lift_cut hk hy hc.cut
  | some a =>
    have hu := ho.1
    have he : Node.cap (Node.inspect C.n C.h z a.1).1=C.value a.1 :=
      congrArg Prod.fst (hz.read a.1 hu)
    have hl := fire_legal hw hr hd hu (C.value a.1)
    simp only [combine,choose,Option.elim,he] at ht ⊢
    refine ⟨hp,hl,ht,?_⟩
    have hu' : Legal w (d+1) m (fire d a (C.value a.1)) := by
      intro p hm; refine ⟨?_,(hl _ hm).2⟩
      unfold fire at hm; split at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      · subst p; exact le_rfl
      · rcases hm with rfl|rfl <;> exact le_rfl
    rw [decode_up _ s hu',fire_decode,transmit_eq hy.small]
    · exact local_cut hk hy ho q
    · unfold relay; split <;> simp [impulse,held]
end
end WM.Cable
