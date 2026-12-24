import WeightedMatching.Track.Edit
namespace WM.Canopy
open Route.Refine Finset Machine Machine.Code
open Layer (Base SetE Arc)
open Track (Scene Place)
open Tower (Profile Messages)
noncomputable section

abbrev Ladder := ℕ → Place
abbrev Stack := List Track.Result
def absent : Track.Result := ((((.empty,.empty),.empty),Save.idle),Track.nil)
def entry (x : Stack) (i : ℕ) := slot i x absent
def state (x : Stack) (i : ℕ) := (entry x i).1
def note (x : Stack) (i : ℕ) := (entry x i).2
def profile (h : ℕ) (p : Ladder) := tab h fun i => (p i).r
def score (B : Base) (n h : ℕ) (p : Ladder) :=
  ∑ i ∈ range h, Track.score B n (p i)
def credit (B : Base) (k n h : ℕ) (a : Scene) (p : Ladder) :=
  ∑ i ∈ range h, Track.credit B k n a (p i)
def size (B : Base) (h : ℕ) (x : Stack) :=
  ∑ i ∈ range h, Track.size B (note x i)
def small (h : ℕ) (x : Stack) := ∑ i ∈ range h, Track.small (note x i)
def Levels (B : Base) (k n h : ℕ) (a : Scene) (p : Ladder) (x : Stack) :=
  ∀ i < h, Track.Valid B k n a (p i) (state x i)
def Frame (B : Base) (n h : ℕ) (a : Scene) (p : Ladder) (d : Scene) (q : Ladder) (y : Stack) :=
  ∀ i < h, Track.Frame B n a (p i) d (q i) (note y i)

structure Output (B : Base) (k n h : ℕ) (a : Scene) (p : Ladder) (d : Scene) (q : Ladder)
    (cost budget : ℕ) (y : Stack) (time : ℕ) : Prop where
  valid : Levels B k n h d q y
  frame : Frame B n h a p d q y
  localCost : time+250*size B h y+score B n h q ≤ score B n h p+cost
  childCost : small h y+credit B k n h d q ≤ credit B k n h a p+budget

variable {B : Base} {k n h i cost budget : ℕ} {a d : Scene} {p q : Ladder}
  {x y : Stack} {r : ℕ → Owners} {f : ℕ → Track.Result} {time : ℕ → ℕ}

theorem Output.weaken (h₀ : Output B k n h a p d q cost budget y t)
    (hc : t'+cost ≤ t+cost') (hb : budget ≤ budget') :
    Output B k n h a p d q cost' budget' y t' :=
  ⟨h₀.valid,h₀.frame,by have := h₀.localCost; omega,by have := h₀.childCost; omega⟩
@[simp] theorem profile_length (p : Ladder) (h : ℕ) : (profile h p).length=h := tab_length .. 
theorem level_eq (p : Ladder) (hi : i<h) : Tower.level (profile h p) i=(p i).r :=
  tab_slot hi _ _
theorem profile_eq {rs : Profile} (hh : rs.length=h) (h₀ : ∀ i<h, (p i).r=Tower.level rs i) :
    profile h p=rs := by
  apply List.ext_getElem (by rw [profile_length,hh])
  intro i hi hi'
  rw [profile_length] at hi
  simp only [profile,tab,List.getElem_map,List.getElem_range,h₀ _ hi,Tower.level,
    List.getElem?_eq_getElem hi',Option.getD_some]

theorem assemble (ha : ∀ i < h, Track.Done B k n a (p i) d (q i) cost budget (f i) (time i)) :
    Output B k n h a p d q (h*cost) (h*budget) (tab h f) (∑ i ∈ range h, time i) := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,?_,?_⟩
  · rw [state,entry,tab_slot hi]; exact (ha _ hi).valid
  · rw [note,entry,tab_slot hi]; exact (ha _ hi).frame
  · rw [size,score,score,mul_sum,← sum_add_distrib,← sum_add_distrib,
      show h * cost=(∑ _i ∈ range h, cost) by simp,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [note,entry,tab_slot (mem_range.mp hi)]
    exact (ha i (mem_range.mp hi)).localCost
  · rw [small,credit,credit,← sum_add_distrib,show h * budget=(∑ _i ∈ range h, budget) by simp,
      ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [note,entry,tab_slot (mem_range.mp hi)]
    exact (ha i (mem_range.mp hi)).childCost

namespace P
def absent {A : Type} : Code ℝ (fun _ : A => Canopy.absent) :=
  let w := ((atom .empty).pair (atom .empty)).pair (atom .empty)
  (w.pair ((atom .empty).pair (atom .empty))).pair Track.P.emptyLog
def entry : Code ℝ (fun a : Stack × ℕ => Canopy.entry a.1 a.2) :=
  (arg.snd.pair (arg.fst.pair absent)).seq nth
def state : Code ℝ (fun a : Stack × ℕ => Canopy.state a.1 a.2) := entry.fst
def note : Code ℝ (fun a : Stack × ℕ => Canopy.note a.1 a.2) := entry.snd
theorem entry_time (x : Stack) (i : ℕ) : entry.time (x,i) ≤ 15*i+90 := by
  have := nth_time (W:=ℝ) i x Canopy.absent
  unfold entry absent Track.P.emptyLog; scalar_time; omega
theorem state_time (x : Stack) (i : ℕ) : state.time (x,i) ≤ 15*i+92 := by
  have := entry_time x i; unfold state; scalar_time; omega
theorem note_time (x : Stack) (i : ℕ) : note.time (x,i) ≤ 15*i+92 := by
  have := entry_time x i; unfold note; scalar_time; omega
end P
end
end WM.Canopy
