import WeightedMatching.Canopy.Stack
namespace WM.Canopy
open Route.Refine Finset Machine Machine.Code
open Layer (Base)
open Track (Scene Place)
noncomputable section

def overhead (h : ℕ) := (50*h+600)*(h+1)
variable {B : Base} {k n h cost budget : ℕ} {a d : Scene} {p q : Ladder}
  {x y : Stack} {r : ℕ → Owners}
  {Γ : Type} {m : Γ → ℕ} {f : Γ × ℕ → Track.Result} {time : ℕ → ℕ}

theorem pack (height : Code ℝ m) (body : Code ℝ f) (u : Γ)
    (hh : m u=h) (hc : height.time u ≤ 30)
    (ht : ∀ i < h, body.time (u,i) ≤ time i+40*i+450)
    (ha : ∀ i < h, Track.Done B k n a (p i) d (q i) cost budget (f (u,i)) (time i)) :
    Output B k n h a p d q (h*cost+overhead h) (h*budget)
      (tab h fun i => f (u,i)) ((height.tabulate body).time u) := by
  have hv := assemble (f:=fun i => f (u,i)) ha
  apply hv.weaken _ le_rfl
  have hs := height.tabulate_time body u; rw [hh] at hs
  have he : ∑ i ∈ range h, body.time (u,i) ≤ ∑ i ∈ range h, (time i+(40*h+450)) := by
    refine sum_le_sum fun i hi => ?_; have := ht i (mem_range.mp hi); have := mem_range.mp hi; omega
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at he
  unfold overhead; ring_nf at he ⊢; omega

theorem pack_exists (height : Code ℝ m) (body : Code ℝ f) (u : Γ)
    (hh : m u=h) (hc : height.time u ≤ 30)
    (ht : ∀ i < h, body.time (u,i) ≤ time i+40*i+450)
    (ha : ∀ i < h, ∃ c, Track.Done B k n a (p i) d ⟨r i,c⟩ cost budget (f (u,i)) (time i)) :
    ∃ q, (∀ i, (q i).r=r i) ∧ Output B k n h a p d q (h*cost+overhead h) (h*budget)
      (tab h fun i => f (u,i)) ((height.tabulate body).time u) := by
  classical
  let c := fun i => if hi : i<h then (ha i hi).choose else Save.empty
  refine ⟨fun i => ⟨r i,c i⟩,fun _ => rfl,pack height body u hh hc ht ?_⟩
  intro i hi; simp only [c,dif_pos hi]; exact (ha _ hi).choose_spec

abbrev Mark := (ℕ × ℕ × Save.Gains) × Stack × ℕ
abbrev Shift := (ℕ × ℕ) × Stack × ℕ × ℝ
def mark (h n : ℕ) (g : Save.Gains) (x : Stack) (v : ℕ) :=
  tab h fun i => Track.mark n g (state x i) v
def shift (h n : ℕ) (x : Stack) (v : ℕ) (d : ℝ) :=
  tab h fun i => Track.shift n (state x i) v d
def expense (n h : ℕ) := h*Track.rate n+overhead h
def budgetAt (k n h : ℕ) := h*Track.quota k n

namespace P
def markAt : Code ℝ (fun a : Mark × ℕ =>
    Track.mark a.1.1.2.1 a.1.1.2.2 (Canopy.state a.1.2.1 a.2) a.1.2.2) :=
  (arg.fst.fst.snd.pair (((arg.fst.snd.fst.pair arg.snd).seq state).pair arg.fst.snd.snd)).seq Track.P.mark
def shiftAt : Code ℝ (fun a : Shift × ℕ =>
    Track.shift a.1.1.2 (Canopy.state a.1.2.1 a.2) a.1.2.2.1 a.1.2.2.2) :=
  let y := (arg.fst.snd.fst.pair arg.snd).seq state
  ((arg.fst.fst.snd.pair (y.pair arg.fst.snd.snd.fst)).pair arg.fst.snd.snd.snd).seq Track.P.shift
def mark : Code ℝ (fun a : Mark => Canopy.mark a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2) :=
  arg.fst.fst.tabulate markAt
def shift : Code ℝ (fun a : Shift => Canopy.shift a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2) :=
  arg.fst.fst.tabulate shiftAt

theorem markAt_time (h n : ℕ) (g : Save.Gains) (x : Stack) (v i : ℕ) :
    markAt.time (((h,n,g),x,v),i) ≤ Track.P.mark.time ((n,g),Canopy.state x i,v)+40*i+450 := by
  have := state_time x i; unfold markAt; scalar_time; omega
theorem shiftAt_time (h n : ℕ) (x : Stack) (v : ℕ) (d : ℝ) (i : ℕ) :
    shiftAt.time (((h,n),x,v,d),i) ≤ Track.P.shift.time ((n,Canopy.state x i,v),d)+40*i+450 := by
  have := state_time x i; unfold shiftAt; scalar_time; omega
end P

variable {N v : ℕ}
theorem Levels.mark (hx : Levels B k n h a p x) (hb : Ruler.Limits B n k N)
    (hv : v ∈ B.X) (hz : v ∉ a.Z) (hm : B.X.card ≤ 2^n) :
    ∃ q, (∀ i, (q i : Place).r=(p i).r) ∧ Output B k n h a p (a.mark v) q (expense n h)
      (budgetAt k n h) (Canopy.mark h n a.g x v) (P.mark.time ((h,n,a.g),x,v)) := by
  refine pack_exists (r:=fun i => (p i).r) arg.fst.fst P.markAt ((h,n,a.g),x,v)
    rfl (by scalar_time; omega) (fun i _ => P.markAt_time h n a.g x v i) ?_
  intro i hi
  obtain ⟨c,hy⟩ := (hx i hi).mark hb hv hz hm
  exact ⟨c,by simpa only [mul_one] using hy.done⟩

theorem Levels.shift (hx : Levels B k n h a p x) (hv : v ∈ B.X) (b : ℝ) :
    Output B k n h a p (a.shift n v b) p (expense n h) 0 (Canopy.shift h n x v b)
      (P.shift.time ((h,n),x,v,b)) := by
  have hz := pack (B:=B) (k:=k) (n:=n) (h:=h) (a:=a) (d:=a.shift n v b) (p:=p) (q:=p)
    (cost:=Track.rate n) (budget:=0) arg.fst.fst P.shiftAt ((h,n),x,v,b)
    rfl (by scalar_time; omega) (fun i _ => P.shiftAt_time h n x v b i)
    (fun i hi => by simpa only [mul_one,mul_zero] using ((hx i hi).shift hv b).done)
  rw [mul_zero] at hz; exact hz
end
end WM.Canopy
