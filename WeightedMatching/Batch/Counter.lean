import WeightedMatching.Round.Increment

/-!
# Reading counters and deciding which edges to report (§5.3–5.4)

For each forest keep a signed sum and the sum of the magnitudes. They
are the difference and the sum of its two nonnegative counters. This
permits a single threshold test per forest. When that test succeeds the
entire edge is reset. The weight used for the charge is its old weight.
-/
namespace WM.Batch
open Scale Round
noncomputable section

structure Tick where
  net : ℝ
  mass : ℝ

namespace Tick

def zero : Tick := ⟨0,0⟩
def single (x : ℝ) : Tick := ⟨x,|x|⟩
def plus (c t : Tick) : Tick := ⟨c.net+t.net,c.mass+t.mass⟩
def mul (a : ℝ) (t : Tick) : Tick := ⟨a*t.net,|a| * t.mass⟩
def Good (t : Tick) := |t.net| ≤ t.mass

theorem good_zero : Good zero := by simp [Good,zero]
theorem good_single (x : ℝ) : Good (single x) := le_rfl
theorem Good.nn {c : Tick} (h : c.Good) : 0 ≤ c.mass := (abs_nonneg _).trans h
theorem Good.add {c d : Tick} (h : c.Good) (k : d.Good) : (c.plus d).Good :=
  (abs_add_le _ _).trans (add_le_add h k)
theorem Good.scale {c : Tick} (h : c.Good) (a : ℝ) : (mul a c).Good := by
  unfold Good mul
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

def total {κ : Type} (F : Finset κ) (t : κ → Tick) : Tick :=
  ⟨∑ i ∈ F, (t i).net, ∑ i ∈ F, (t i).mass⟩

theorem good_total {κ : Type} {F : Finset κ} {t : κ → Tick} (h : ∀ i ∈ F, (t i).Good) :
    (total F t).Good := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

end Tick

variable {ι κ P : Type}

abbrev ArrayT (ι κ : Type) := ι → κ → Tick

structure Store (ι κ : Type) where
  saved : Vec ι
  C : ArrayT ι κ

def initial : Store ι κ := ⟨fun _ => 1,fun _ _ => Tick.zero⟩

def add (s : Store ι κ) (d : ArrayT ι κ) : Store ι κ :=
  ⟨s.saved,fun e i => (s.C e i).plus (d e i)⟩

def read (F : Finset κ) (s : Store ι κ) (e : ι) :=
  s.saved e + (Tick.total F (s.C e)).net

def weight (F : Finset κ) (S : State ι) (s : Store ι κ) :=
  dot S.live S.w fun e => (Tick.total F (s.C e)).mass

def Sound (E : Finset ι) (F : Finset κ) (D : ArrayT ι κ) :=
  ∀ e ∈ E, ∀ i ∈ F, (D e i).Good

structure Rep (M K : ℝ) (F : Finset κ) (S : State ι) (s : Store ι κ) : Prop where
  good : Sound S.live F s.C
  val : ∀ e ∈ S.live, read F s e = S.s e
  tight : ∀ e ∈ S.live, Reset M K (s.saved e) (S.w e)

def load (F : Finset κ) (S : State ι) (d : ArrayT ι κ) :=
  dot S.live S.w fun e => (Tick.total F (d e)).mass

structure Pulse (G : System ι P) (M K : ℝ) (F : Finset κ)
    (S : State ι) (q : Query P) (d : ArrayT ι κ) : Prop where
  good : Sound S.live F d
  charge : load F S d ≤ eta K
  error : l1 S.live (fun e => (Tick.total F (d e)).net - target G K S q e) ≤ tol M

def Reports (K : ℝ) (F : Finset κ) (S : State ι) (s : Store ι κ) (H : Finset ι) :=
  ∀ e, e ∈ H ↔ e ∈ S.live ∧ ∃ i ∈ F, eta K ≤ F.card * S.w e * (s.C e i).mass

variable {G : System ι P} {F : Finset κ} {S : State ι} {s : Store ι κ}
    {M K : ℝ} {d : ArrayT ι κ} {e : ι} {H : Finset ι}

theorem Rep.initial (G : System ι P) (F : Finset κ) (hm : 1 ≤ M) (hk : 1 ≤ K) :
    Rep M K F (State.start G) initial := by
  refine ⟨fun _ _ _ _ => Tick.good_zero,?_,fun _ _ => Reset.initial hm hk⟩
  simp [read,Batch.initial,Tick.total,Tick.zero,State.start]

theorem weight_zero (G : System ι P) (F : Finset κ) : weight F (State.start G) initial = 0 := by
  simp [weight,initial,Tick.total,Tick.zero,dot]

theorem weight_nn (hv : Valid G M K S) (hm : 0 < M) (h : Sound S.live F s.C) :
    0 ≤ weight F S s :=
  Finset.sum_nonneg fun e he => mul_nonneg (hv.nonneg hm _ he) (Tick.good_total (h e he)).nn

theorem add_sound (h : Sound S.live F s.C) (hd : Sound S.live F d) :
    Sound S.live F (add s d).C := fun e he i hi => (h e he i hi).add (hd e he i hi)

theorem read_add (F : Finset κ) (s : Store ι κ) (d : ArrayT ι κ) (e : ι) :
    read F (add s d) e = read F s e + (Tick.total F (d e)).net := by
  simp only [read,add,Tick.total,Tick.plus,Finset.sum_add_distrib,add_assoc]

theorem weight_add (F : Finset κ) (S : State ι) (s : Store ι κ) (d : ArrayT ι κ) :
    weight F S (add s d) = weight F S s + load F S d := by
  simp only [weight,load,dot,add,Tick.total,Tick.plus,Finset.sum_add_distrib,mul_add]

theorem Reports.unseen (hr : Reports K F S s H) (hc : 0 < F.card)
    (hw : 0 ≤ S.w e) (hs : Sound S.live F s.C) (he : e ∈ S.live) (hn : e ∉ H) :
    S.w e * |read F s e - s.saved e| ≤ eta K := by
  have hf : (0:ℝ) < F.card := by exact_mod_cast hc
  rw [read,add_sub_cancel_left]
  apply le_trans (mul_le_mul_of_nonneg_left (Tick.good_total (hs e he)) hw)
  apply le_of_mul_le_mul_left _ hf
  simp only [Tick.total,Finset.mul_sum,← mul_assoc]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum
    (s := F) (f := fun i => F.card*S.w e*(s.C e i).mass) (g := fun _ => eta K)
    (fun i hi => (lt_of_not_ge fun hh => hn ((hr e).mpr ⟨he,i,hi,hh⟩)).le)

theorem Reports.spent (hr : Reports K F S s H) (hw : 0 ≤ S.w e)
    (hs : Sound S.live F s.C) (he : e ∈ H) :
    eta K ≤ F.card * (S.w e * (Tick.total F (s.C e)).mass) := by
  obtain ⟨he',i,hi,ht⟩ := (hr e).mp he
  rw [← mul_assoc]
  apply ht.trans
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun i => (s.C e i).mass) (fun j hj => (hs e he' j hj).nn) hi)
    (mul_nonneg (by positivity) hw)

end
end WM.Batch
