import WeightedMatching.Protect.Score
import WeightedMatching.Index

namespace WM.Protect
open Scale Robust Lift Expansion Machine Trie Tree
noncomputable section

abbrev Task := Schedule × VS × Labels
abbrev Result := (Trie.T ℝ × Trie.T ℝ) × Arcs × ℝ

def liftEdge (a : Label) : Arc ℝ :=
  ((number a.2.1,src a.2.1,dst a.2.1,a.1),a.2.2)

def runTrial (F : UnitPrice) (x : Task) (i : ℕ) :=
  let t := theta x.2.2
  let T := trial (2^x.1.2.1) t i
  let E := x.2.2.map liftEdge
  let q := compute F ((x.1,x.2.1,E),t,T)
  score x.1.1 T x.2.2 q

def keep (c : ℕ) (a b : Pick) :=
  if decide (b.2.1.length ≤ c) && !(decide (a.2.2 ≤ b.2.2)) then b else a

def remaining (s : Schedule) (m : ℕ) :=
  maxSize s.2.2.2.2 s.2.1 s.2.2.2.1 - m

def select (F : UnitPrice) (x : Task) (m : ℕ) :=
  let l := x.2.2
  let z := baseline l
  if decide (theta l ≤ 0) then z else
    (List.range (12*x.1.2.1+1)).foldl
      (fun d i => keep (remaining x.1 m) d (runTrial F x i)) z

def result (a : FirstOut) (d : Pick) : Result :=
  ((a.1,d.1),a.2.1.map Prod.snd ++ d.2.1,d.2.2)

def solve (F : UnitPrice) (x : Job) :=
  let a := firstPass F x
  result a (select F (x.1,x.2.1,a.2.2) a.2.1.length)

def value (n : ℕ) (r : Result) : Vec ℕ := price n r.1.1 + price n r.1.2

variable {ι : Type} {G : Net ι ℕ} {a b l : List ι} {vs : VS} {n L N k A C : ℕ}
  {T θ : ℝ} {F : UnitPrice} {p : Code ℝ F} {y : Vec ℕ} {key : ι → ℕ}
variable [DecidableEq ι]

def task (G : Net ι ℕ) (b : List ι) (vs : VS) (key : ι → ℕ) (y : Vec ℕ)
    (n L N k A : ℕ) : Task := ((n,L,N,k,A),vs,b.map (label G key y))

def cap (r : Pick) := r.2.1.length

theorem fold {f : ℕ → Pick} (c : ℕ) (z : Pick) (r : List ℕ)
    (P : Pick → Prop) (hz : P z) (hc : cap z ≤ c) (h : ∀ i ∈ r, P (f i)) :
    let d := r.foldl (fun d i => keep c d (f i)) z
    P d ∧ cap d ≤ c ∧ d.2.2 ≤ z.2.2 ∧ ∀ i ∈ r, cap (f i) ≤ c → d.2.2 ≤ (f i).2.2 := by
  induction r generalizing z with
  | nil => exact ⟨hz,hc,le_rfl,by simp⟩
  | cons i r ih =>
    have he : P (keep c z (f i)) ∧ cap (keep c z (f i)) ≤ c ∧
        (keep c z (f i)).2.2 ≤ z.2.2 ∧
        (cap (f i) ≤ c → (keep c z (f i)).2.2 ≤ (f i).2.2) := by
      simp only [keep,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
        decide_eq_false_iff_not,not_le,cap]
      split
      · next hh => exact ⟨h _ List.mem_cons_self,hh.1,hh.2.le,fun _ => le_rfl⟩
      · next hh => exact ⟨hz,hc,le_rfl,fun hi => le_of_not_gt fun hi' => hh ⟨hi,hi'⟩⟩
    obtain ⟨hp,hs,ha,hb⟩ := ih _ he.1 he.2.1 (fun i hi => h _ (List.mem_cons_of_mem _ hi))
    refine ⟨hp,hs,ha.trans he.2.2.1,?_⟩
    intro j hj h'
    rcases List.mem_cons.mp hj with rfl|hj
    · exact ha.trans (he.2.2.2 h')
    · exact hb j hj h'

variable (h : Data G l vs n L N k) (hs : Split G l a b y k A θ)
include h hs in
theorem data_rest : Data (rest G a.toFinset y) b vs n L N k :=
  h.drop (List.nodup_append.mp hs.nd).2.1 hs.diff (by
    have := hs.perm.length_eq; rw [List.length_append] at this; omega)

theorem lift_eq (G : Net ι ℕ) (key : ι → ℕ) (y : Vec ℕ) (a : List ι) :
    liftEdge ∘ label G key y = encode (rest G a.toFinset y) key := rfl

include h hs in
theorem trial_result (key : ι → ℕ) (hu : UnitBound p n L A C)
    (he : θ = theta (b.map (label G key y))) (ht : 0 < θ) (i : ℕ) :
    let r := runTrial F (task G b vs key y n L N k A) i
    let T := trial (2^L) θ i
    let z := price n r.1
    let B := a.toFinset ∪ saturated (rest G a.toFinset y) T z
    Trial (rest G a.toFinset y) k A L (2^L) T z ∧ Shows G key a n y r ∧
      a.length+cap r = B.card ∧ r.2.2 = cost G B (y+z) := by
  dsimp only [runTrial,task]
  rw [← he,List.map_map,lift_eq G key y a]
  exact ⟨compute_ok (data_rest h hs) key hu (safe_trial ht _ (by positivity) i)
    hs.first.bound,score_spec hs key n _ _⟩

end
end WM.Protect
