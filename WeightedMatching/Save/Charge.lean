import WeightedMatching.Save.Process
namespace WM.Save
open Route.Refine Route.Cut Finset Machine Machine.Code
open Trie (T put)
open Gain (price)
open Route (Verts)
noncomputable section

def addGain (n : ℕ) (g : Gains) (v : ℕ) (d : ℝ) :=
  Gain.put n g v (price n g v+d)
def raise (n : ℕ) (s : Shelf) (i : ℕ) (d : ℝ) : Shelf :=
  let a := entry n s i
  (s.1,put n s.2 (i,a.1,a.2.1+d,a.2.2))
def transfer (n : ℕ) (s : Shelf) (v : ℕ) (d : ℝ) : Shelf :=
  let u := tag n s v
  if decide (u=0) then s else raise n s (u-1) d
namespace P
def addGain : Code ℝ (fun a : ℕ × Gains × ℕ × ℝ => Save.addGain a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  let p := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq Gain.P.price
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair (p.binary arg.snd.snd.snd .plus)))).seq Gain.P.put
def raise : Code ℝ (fun a : ℕ × Shelf × ℕ × ℝ => Save.raise a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  let i := arg.snd.snd.fst
  let s := arg.snd.fst
  let a := (arg.fst.pair (s.pair i)).seq entry
  let b := a.fst.pair ((a.snd.fst.binary arg.snd.snd.snd .plus).pair a.snd.snd)
  s.fst.pair ((arg.fst.pair (s.snd.pair (i.pair b))).seq Trie.P.store)
def transfer : Code ℝ (fun a : ℕ × Shelf × ℕ × ℝ => Save.transfer a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  let u := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq tag
  branch (u.binary (atom .zeroI) .eqI) arg.snd.fst
    ((arg.fst.pair (arg.snd.fst.pair ((u.binary (atom .oneI) .minusI).pair arg.snd.snd.snd))).seq raise)
theorem addGain_time (n : ℕ) (g : Gains) (v : ℕ) (d : ℝ) :
    addGain.time (n,g,v,d) ≤ 620*(n+1) := by
  have := Gain.P.price_time n g v
  have := Gain.P.put_time n g v (price n g v+d)
  unfold addGain; scalar_time; omega
theorem raise_time (n : ℕ) (s : Shelf) (i : ℕ) (d : ℝ) :
    raise.time (n,s,i,d) ≤ 800*(n+1) := by
  have := entry_time n s i
  let a := Save.entry n s i
  have := Trie.P.store_time n s.2 i (a.1,a.2.1+d,a.2.2)
  unfold raise; scalar_time; unfold a at *; omega
set_option maxHeartbeats 600000 in
theorem transfer_time (n : ℕ) (s : Shelf) (v : ℕ) (d : ℝ) :
    transfer.time (n,s,v,d) ≤ 1200*(n+1) := by
  have := tag_time n s v
  have := raise_time n s (Save.tag n s v-1) d
  unfold transfer; scalar_time; split <;> omega
end P

variable {X Y : Verts} {n i j v u : ℕ} {c : Cache} {g : Gains} {s : Shelf}
theorem price_add (hv : v < 2^n) (hu : u < 2^n) (g : Gains) (d : ℝ) :
    price n (addGain n g v d) u=price n g u+if u=v then d else 0 := by
  simp only [addGain,Gain.price_put hv hu]
  by_cases he : u=v
  · subst u; simp
  · simp [he]
theorem amount_add (hf : Route.Tally.Fit n X) (hv : v < 2^n) (g : Gains) (d : ℝ) :
    amount n (addGain n g v d) X=amount n g X+if v ∈ X then d else 0 := by
  rw [amount,amount,sum_congr rfl (fun u hu => price_add hv (hf u hu) g d)]
  simp [sum_add_distrib]

theorem transfer_entry (hi : i < 2^n) (s : Shelf) (v : ℕ) (d : ℝ)
    (hu : tag n s v ≤ 2^n) :
    let a := entry n s i
    entry n (transfer n s v d) i=(a.1,a.2.1+(if tag n s v=i+1 then d else 0),a.2.2) := by
  rw [transfer]; simp only [decide_eq_true_eq]; split
  · next h => simp [h]
  · next h =>
    have ht : tag n s v-1 < 2^n := by omega
    simp only [entry,raise,Route.Panel.lookup_put _ _ _ ht hi]
    split
    · next he =>
      rw [he,if_pos (by omega)]
    · rw [if_neg (by omega),add_zero]

theorem Rep.transfer (h : Rep X n g c s) (hv : v ∈ X) (d : ℝ) :
    Rep X n (addGain n g v d) c (Save.transfer n s v d) := by
  have ht : (Save.transfer n s v d).1=s.1 := by rw [Save.transfer]; split <;> rfl
  refine ⟨h.fit,h.proper,?_,by simp only [tag,ht]; exact h.bounds,by simp only [tag,ht]; exact h.back⟩
  intro i hi
  have hf : Route.Tally.Fit n (c i).1 := fun _ hm => h.fit _ (h.proper _ hi hm)
  rw [transfer_entry hi _ _ _ (h.bounds _ hv)]
  simp only [ready,amount_add hf (h.fit _ hv),h.back _ hv _ hi,h.amount hi,h.cost hi,
    (h.row hi).1,(h.row hi).2,and_self]
end
end WM.Save
