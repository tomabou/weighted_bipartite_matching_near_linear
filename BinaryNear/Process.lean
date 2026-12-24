import BinaryNear.TrialCode
import BinaryNear.UnionCode
import BinaryNear.Rounds

/-! Fixed loop lengths are functions of the original size only. -/
namespace WM.BinaryNear
open Near Machine Machine.Code
noncomputable section

def roundFee (L c : ℕ) := batchFee L c + mergeFee (L+1) (2^L) + 40
def thinFee (L c : ℕ) := (7+(roundFee L c+30))*fuel L + 38*2^L + 135
def recoverFee (L : ℕ) := Peel.bill L (2^L) + restoreFee L (2^L) (2^L) + 60
def price (L c : ℕ) := c + thinFee L c + recoverFee L + 290*2^L + 500

namespace P
variable {f : Fixed}

def round (a : Code ℝ f) : Code ℝ (fun x : (ℕ × ℕ) × Split =>
    BinaryNear.round f x.1.1 x.1.2 x.2) :=
  ((arg.fst.fst.binary (atom .oneI) .plusI).pair (batch a)).seq merge
def fuel : Code ℝ BinaryNear.fuel := (nat 3).binary (arg.binary (atom .oneI) .plusI) .mulI
def rolls (a : Code ℝ f) : Code ℝ (fun x : (ℕ × ℕ) × EList =>
    (BinaryNear.round f x.1.1 x.1.2)^[BinaryNear.fuel x.1.1] ([],x.2)) :=
  times (arg.fst.fst.seq fuel) ((atom .nil).pair arg.snd)
    ((arg.fst.fst.pair arg.snd).seq (round a))
def all : Code ℝ BinaryNear.all := arg.fst.append arg.snd
def thin (a : Code ℝ f) : Code ℝ (fun x : (ℕ × ℕ) × EList =>
    BinaryNear.thin f x.1.1 x.1.2 x.2) := (rolls a).seq all
def recover : Code ℝ (fun x : ℕ × EList => BinaryNear.recover x.1 x.2) :=
  (arg.fst.pair (Peel.P.solve.pair arg.snd)).seq Near.P.restore
def atLevel (a : Code ℝ f) : Code ℝ (fun x : ℕ × Input ℝ =>
    BinaryNear.recover x.1 (BinaryNear.thin f x.1 x.2.1.2 (f x))) :=
  (arg.fst.pair (((arg.fst.pair arg.snd.fst.snd).pair a).seq (thin a))).seq recover
def solve (a : Code ℝ f) : Code ℝ (BinaryNear.solve f) :=
  (Near.P.level.pair arg).seq (atLevel a)

variable {a : Code ℝ f} {c : ℕ → ℕ} {L q : ℕ} {z : Split} {l : EList}

theorem round_time (hc : Certified L a c) (h : Good L q (BinaryNear.all z)) :
    (round a).time ((L,q),z) ≤ roundFee L (c L) := by
  have hb := batch_time hc h
  have hg : Good L q (BinaryNear.all (BinaryNear.batch f L q z)) :=
    (trials_spec hc h (BinaryNear.tests (BinaryNear.bound L))).1
  have hm := (merge_time (L+1) (BinaryNear.batch f L q z)).trans
    (show mergeFee (L+1) (BinaryNear.all (BinaryNear.batch f L q z)).length ≤
      mergeFee (L+1) (2^L) from Nat.add_le_add_right (Nat.mul_le_mul_left _ hg.length) _)
  unfold round roundFee; scalar_time; omega

theorem rolls_time (hc : Certified L a c) (h : Good L q l) :
    (rolls a).time ((L,q),l) ≤ (7+(roundFee L (c L)+30))*BinaryNear.fuel L + 90 := by
  unfold rolls
  apply le_trans (times_inv _ _ _ _
    (fun z => Good L q (BinaryNear.all z) ∧ Free z.1) (roundFee L (c L)+30) ?_ ?_)
  · unfold fuel; scalar_time; rw [nat_time]; omega
  · exact ⟨h,Free.empty⟩
  · rintro y ⟨hy,hf⟩
    obtain ⟨h₁,h₂,_⟩ := single_round hc hy hf
    refine ⟨?_,h₁,h₂⟩
    have := round_time hc hy
    scalar_time; omega

theorem all_time (z : Split) : all.time z ≤ 38*(BinaryNear.all z).length + 25 := by
  unfold all BinaryNear.all
  apply le_trans (append_le _ _ _)
  scalar_time; rw [List.length_append]; omega

theorem thin_time (hc : Certified L a c) (h : Good L q l) :
    (thin a).time ((L,q),l) ≤ thinFee L (c L) := by
  have := rolls_time hc h
  have := (thin_spec hc h).1.length
  have he := all_time ((BinaryNear.round f L q)^[BinaryNear.fuel L] ([],l))
  unfold thin thinFee; scalar_time
  unfold BinaryNear.thin at *
  omega

theorem recover_time (h : Good L q l) (hf : Free l) :
    recover.time (L,l) ≤ recoverFee L := by
  obtain ⟨_,ht,hp⟩ := recover_spec h hf
  have hw := h.length
  have hu : Peel.bill L l.length ≤ Peel.bill L (2^L) := by unfold Peel.bill; gcongr
  have hv : restoreFee L (Peel.solve L l).length l.length ≤ restoreFee L (2^L) (2^L) :=
    by unfold restoreFee; gcongr
  have := Near.P.restore_time L (Peel.solve L l) l
  unfold recover recoverFee; scalar_time; omega

theorem split_time (a : Code ℝ f) (i : Input ℝ) :
    let L := level i
    let s := f (L,i)
    (solve a).time i ≤ Near.P.level.time i + a.time (L,i) +
      (thin a).time ((L,i.1.2),s) + recover.time (L,BinaryNear.thin f L i.1.2 s) + 100 := by
  unfold solve atLevel; scalar_time; omega

theorem solve_time {G : Instance ℝ} (hc : Certified (level G.input) a c) (hs : Simple G)
    (hp : ∃ m, Perfect G m) :
    (solve a).time G.input ≤ price (level G.input) (c (level G.input)) := by
  have hb := (parameters hp).1
  obtain ⟨hr,_,ht⟩ := hc _ hs hp hb
  have h := initial hs hp hr hb
  obtain ⟨hg,hf,_⟩ := thin_spec hc h
  have hu := thin_time hc h
  have hv := recover_time hg hf
  have hh : Near.P.level.time G.input ≤ 290*2^(level G.input)+310 :=
    (Near.P.level_time _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 290 hb) _)
  apply (split_time a G.input).trans
  change Near.P.level.time G.input + a.time (level G.input,G.input) +
    (thin a).time ((level G.input,G.r),f (level G.input,G.input)) +
    recover.time (level G.input,BinaryNear.thin f (level G.input) G.r
      (f (level G.input,G.input))) + 100 ≤ _
  unfold price; omega

end P
end
end WM.BinaryNear
