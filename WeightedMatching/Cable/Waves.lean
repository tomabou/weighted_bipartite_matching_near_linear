import WeightedMatching.Cable.Local

/-! A wave is the list of direct injections. Only its mathematical
interpretation enumerates paths. The executable evaluator uses forests. -/
namespace WM.Cable
open Batch Finset
noncomputable section

abbrev Scene := ℕ → Board
abbrev Tap := ℕ × ℕ × ℝ
abbrev Wave := List Tap
abbrev Output := Oracle.Answer × Wave × Wave
def fan (s : Scene) (d : ℕ) : Wire.Fan ℝ := fun i j => port (s (d+i) j)
def transmit (b : ℕ) (y : Board) (z : Data) : Data :=
  fun j => ∑ i ∈ range b, input z (port (y j) i)
def signal (b d : ℕ) (s : Scene) (p : Tap) :=
  Wire.spread b (fan s d) (p.1-d) (impulse p.2.1 p.2.2)
def decode (b d : ℕ) (s : Scene) (l : Wave) := (l.map (signal b d s)).sum
def Legal (w d m : ℕ) (l : Wave) :=
  ∀ p ∈ l, d≤p.1 ∧ p.1≤m ∧ p.2.1<2^w
def Small (b : ℕ) (y : Board) := ∀ i, (y i).length≤b

variable {s : Scene} {d b w m : ℕ} {y : Board} {z : Data} {p : Tap} {l : Wave}
theorem transmit_eq (hy : Small b y) (hz : z 0=0) : transmit b y z=board y z :=
  funext fun v => (pull_eq hz (hy v)).symm
theorem transmit_add (b : ℕ) (y : Board) (x z : Data) :
    transmit b y (x+z)=transmit b y x+transmit b y z := by
  funext v; simp only [transmit,input,Pi.add_apply,Tick.scale_add,sum_add_distrib]
@[simp] theorem transmit_zero (b : ℕ) (y : Board) : transmit b y 0=0 := by
  funext v; simp [transmit,input]
theorem above (s : Scene) (d : ℕ) : Wire.above (fan s d)=fan s (d+1) := by
  funext i j k; simp only [Wire.above,fan,show d+(i+1)=d+1+i by omega]
theorem here (b d : ℕ) (s : Scene) (i : ℕ) (x : ℝ) :
    signal b d s (d,i,x)=impulse i x := by simp [signal,Wire.spread]
theorem signal_up (b : ℕ) (s : Scene) (hp : d+1≤p.1) :
    signal b d s p=transmit b (s d) (signal b (d+1) s p) := by
  funext j; rw [signal,show p.1-d=p.1-(d+1)+1 by omega,Wire.spread,above]; simp only [Tick.total_sum]
  rfl
@[simp] theorem decode_nil (b d : ℕ) (s : Scene) : decode b d s []=0 := rfl
@[simp] theorem decode_cons (b d : ℕ) (s : Scene) (p : Tap) (l : Wave) :
    decode b d s (p::l)=signal b d s p+decode b d s l := by simp [decode]
theorem decode_up (b : ℕ) (s : Scene) (hl : Legal w (d+1) m l) :
    decode b d s l=transmit b (s d) (decode b (d+1) s l) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [decode_cons,signal_up b s (hl _ List.mem_cons_self).1,
      ih (fun _ hm => hl _ (List.mem_cons_of_mem p hm)),decode_cons,transmit_add]

theorem Legal.lower (hl : Legal w (d+1) m l) : Legal w d m l :=
  fun p hp => ⟨Nat.le_of_succ_le (hl p hp).1,(hl p hp).2⟩
theorem Legal.cons (hl : Legal w d m l) (ha : d≤p.1) (hb : p.1≤m) (hc : p.2.1<2^w) :
    Legal w d m (p::l) := by
  intro q h; rcases List.mem_cons.mp h with rfl|hq
  · exact ⟨ha,hb,hc⟩
  · exact hl _ hq
theorem legal_nil (w d m : ℕ) : Legal w d m [] := by simp [Legal]

structure Delivers (b w d m : ℕ) (s : Scene) (E : Layer.SetE) (q : Oracle.Q) (x : Output) : Prop where
  first : Legal w d m x.2.1
  second : Legal w d m x.2.2
  price : Price E q (decode b d s x.2.1)
  cut : Cut E q (decode b d s x.2.2)
def length (x : Output) := x.2.1.length+x.2.2.length

end
end WM.Cable
