import WeightedMatching.Chain.Design
namespace WM.Chain.P
open Machine Machine.Code
open Route.Game.P (width width_time)
noncomputable section

def root (D : ℕ) : Code ℝ (Sizing.root D) :=
  ((nat 5).binary (arg.binary (nat D) .divI) .plusI).seq width
def term (D J r : ℕ) : Code ℝ (Chain.term D J r) := (root D).seq (powI (J*r))
def length (D J r : ℕ) : Code ℝ (Chain.length D J r) := arg.fst.snd.seq (term D J r)
def capacity (D J r : ℕ) : Code ℝ (Chain.capacity D J r) :=
  (((nat 3).binary arg.snd.fst .mulI).binary (length D J r) .plusI).binary (atom .oneI) .plusI
def cal (D J r : ℕ) : Code ℝ (Chain.cal D J r) :=
  (arg.fst.pair ((capacity D J r).pair (length D J r))).pair arg.snd.snd
def robust : Code ℝ (fun a : ℕ × ℕ × ℕ => Robust.maxSize a.1 a.2.1 a.2.2) :=
  let b := (nat 8).binary arg.snd.fst .mulI
  let m := (atom .oneI).binary ((nat 2).binary b .mulI) .plusI
  let v := ((nat 3).binary m .mulI).binary arg.fst .mulI
  (((nat 2).binary arg.fst .mulI).binary v .plusI).binary arg.snd.snd .mulI
def initialSize (D J r : ℕ) : Code ℝ (Chain.initialSize D J r) :=
  ((arg.fst.seq (Sizing.P.loss D)).pair (arg.fst.snd.pair (length D J r))).seq robust
def smaller (D J r : ℕ) : Code ℝ (Chain.smaller D J r) :=
  let u := (arg.fst.fst.seq Atlas.P.next).pair arg.fst.snd
  let a := (initialSize D J r).binary (length D J r) .plusI
  let m := (nat (2*Canopy.height D+1)).binary a .mulI
  u.pair (m.pair (arg.snd.snd.binary (atom .oneI) .plusI))
def params (D J : ℕ) : (r : ℕ) → Code ℝ (Chain.params D J r)
  | 0 => arg.fst.fst.pair arg.snd.snd
  | r+1 => (cal D J r).pair ((smaller D J r).seq (params D J r))

theorem root_time (D k : ℕ) : (root D).time k ≤ 40*(D+k+6) := by
  have := width_time (5+k/D); have := Nat.div_le_self k D
  unfold root; scalar_time; simp only [nat_time]; omega
theorem term_time (D J r k : ℕ) : (term D J r).time k ≤ 40*(D+k+J*r+7) := by
  have := root_time D k; unfold term; scalar_time; rw [powI_time]; omega
theorem length_time (D J r : ℕ) (a : Request) :
    (length D J r).time a ≤ 40*(D+a.1.2+J*r+8) := by
  have := term_time D J r a.1.2; unfold length; scalar_time; omega
theorem cal_time (D J r : ℕ) (a : Request) :
    (cal D J r).time a ≤ 100*(D+a.1.2+J*r+10) := by
  have := length_time D J r a; unfold cal capacity; scalar_time; rw [nat_time]; omega
theorem robust_time (x : ℕ × ℕ × ℕ) : robust.time x ≤ 150 := by
  unfold robust; scalar_time; simp only [nat_time]; decide
theorem smaller_time (D J r : ℕ) (a : Request) :
    (smaller D J r).time a ≤ 220000*(D+1)^2+200*(a.1.2+J*r+10) := by
  have := length_time D J r a
  have := Sizing.P.loss_time D a.1
  have := robust_time (Sizing.loss D a.1,a.1.2,Chain.length D J r a)
  unfold smaller initialSize Atlas.P.next; scalar_time
  simp only [nat_time,Canopy.height,Ruler.depth]; ring_nf at *; omega

theorem params_time (D J r : ℕ) (a : Request) :
    (params D J r).time a ≤ (r+1)*(230000*(D+1)^2+400*(a.1.2+J*r+10)) := by
  induction r generalizing a with
  | zero =>
    change ((arg (W:=ℝ) (Γ:=Request)).fst.fst.pair arg.snd.snd).time a ≤ _
    scalar_time; ring_nf; omega
  | succ r ih =>
    have := ih (Chain.smaller D J r a)
    have := smaller_time D J r a; have := cal_time D J r a
    change ((cal D J r).pair ((smaller D J r).seq (params D J r))).time a ≤ _
    scalar_time; simp only [Chain.smaller] at *; ring_nf at *; omega
end
end WM.Chain.P
