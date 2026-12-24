import WeightedMatching.Partition.Rows
namespace WM.Partition
open Route.Refine Route.Cut Finset Machine Machine.Code
open Trie (T lookup put)
open Route (Verts)
open Layer (Base SetE Arc L R)
open Save (Gains countAt amount cut)
noncomputable section

def mark (n : ℕ) (x : State) (i : ℕ) : State :=
  let a := get n x i
  (x.1,put n x.2 (i,a.1+1,a.2))
def shift (n : ℕ) (x : State) (i : ℕ) (d : ℝ) : State :=
  let a := get n x i
  (x.1,put n x.2 (i,a.1,a.2.1+d,a.2.2))
def debit (n : ℕ) (x : State) (e : Arc) (i : ℕ) : ℕ × Row :=
  let a := get n x i
  (i,a.1,a.2.1,a.2.2-view (n,x.1.1,i) e)
def erase (n : ℕ) (x : State) (e : Arc) (i j : ℕ) : State :=
  (x.1,put n (put n x.2 (debit n x e i)) (debit n x e j))

variable {B : Base} {n i j v : ℕ} {H : SetE} {Z : Verts} {r : Owners} {g : Gains}
  {x : State} {e : Arc}

namespace Rep
variable (h : Rep B n H Z r g x)
include h
theorem mark (hv : v ∈ B.X) (hz : v ∉ Z) :
    Rep B n H (insert v Z) r g (Partition.mark n x (r v)) := by
  refine ⟨h.labels,h.index,h.fit,fun j hj => ?_⟩
  have ht := h.bound hv
  simp only [Partition.mark,get,Route.Panel.lookup_put _ _ _ ht hj]
  change (if j=r v then ((get n x (r v)).1+1,(get n x (r v)).2) else get n x j)=_
  rw [h.rows _ ht,h.rows _ hj]
  by_cases he : j=r v
  · subst j; simp [data,Save.countAt_insert hz]
  · simp [data,Save.countAt_insert hz,he,Ne.symm he]

theorem shift (hf : Route.Tally.Fit n B.X) (hv : v ∈ B.X) (d : ℝ) :
    Rep B n H Z r (Save.addGain n g v d) (Partition.shift n x (r v) d) := by
  refine ⟨h.labels,h.index,h.fit,fun j hj => ?_⟩
  have ht := h.bound hv
  have hu : Route.Tally.Fit n (fiber B.X r j) := fun _ hm => hf _ (fiber_sub _ _ _ hm)
  simp only [Partition.shift,get,Route.Panel.lookup_put _ _ _ ht hj]
  change (if j=r v then ((get n x (r v)).1,(get n x (r v)).2.1+d,(get n x (r v)).2.2) else get n x j)=_
  rw [h.rows _ ht,h.rows _ hj,data,data,data,Save.amount_add hu (hf _ hv)]
  by_cases he : j=r v
  · subst j; simp [hv]
  · simp [he,Ne.symm he]

theorem debit (hs : H ⊆ B.E) (he : e ∈ H) (hi : i<2^n) :
    Partition.debit n x e i=(i,data B n (H.erase e) Z r g i) := by
  rw [Partition.debit,h.rows _ hi,tax_same (hs he) h.labels]
  simp only [data,cut_erase hs he]
theorem erase (hs : H ⊆ B.E) (he : e ∈ H) :
    Rep B n (H.erase e) Z r g (Partition.erase n x e (r (L e)) (r (R e))) := by
  obtain ⟨hv,hw⟩ := B.ends _ (hs he)
  have hi := h.bound hv
  have hj := h.bound hw
  refine ⟨h.labels,h.index,h.fit,fun u hu => ?_⟩
  simp only [Partition.erase,get,h.debit hs he hi,h.debit hs he hj,
    Route.Panel.lookup_put _ _ _ hj hu,Route.Panel.lookup_put _ _ _ hi hu]
  split
  · next ha => rw [ha]
  · next ha =>
    split
    · next hb => rw [hb]
    · next hb =>
      change get n x u=_
      rw [h.rows _ hu,data,data,Save.erase_cut hs he r hb ha]
end Rep

namespace P
def mark : Code ℝ (fun a : ℕ × State × ℕ => Partition.mark a.1 a.2.1 a.2.2) :=
  let z := (get.fst.binary (atom .oneI) .plusI).pair get.snd
  arg.snd.fst.fst.pair ((arg.fst.pair (arg.snd.fst.snd.pair (arg.snd.snd.pair z))).seq Trie.P.store)
def shift : Code ℝ (fun a : (ℕ × State × ℕ) × ℝ => Partition.shift a.1.1 a.1.2.1 a.1.2.2 a.2) :=
  let u := arg.fst.seq get
  let z := u.fst.pair ((u.snd.fst.binary arg.snd .plus).pair u.snd.snd)
  arg.fst.snd.fst.fst.pair ((arg.fst.fst.pair (arg.fst.snd.fst.snd.pair
    (arg.fst.snd.snd.pair z))).seq Trie.P.store)
def debit : Code ℝ (fun a : (ℕ × State × Arc) × ℕ => Partition.debit a.1.1 a.1.2.1 a.1.2.2 a.2) :=
  let x := arg.fst.snd.fst
  let u := (arg.fst.fst.pair (x.pair arg.snd)).seq get
  let c := ((arg.fst.fst.pair (x.fst.fst.pair arg.snd)).pair arg.fst.snd.snd).seq view
  arg.snd.pair (u.fst.pair (u.snd.fst.pair (u.snd.snd.binary c .minus)))
def erase : Code ℝ (fun a : (ℕ × State × Arc) × ℕ × ℕ =>
    Partition.erase a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2) :=
  let n := arg.fst.fst
  let x := arg.fst.snd.fst
  let u := (arg.fst.pair arg.snd.fst).seq debit
  let v := (arg.fst.pair arg.snd.snd).seq debit
  let y := (n.pair (x.snd.pair u)).seq Trie.P.store
  x.fst.pair ((n.pair (y.pair v)).seq Trie.P.store)

theorem mark_time (n : ℕ) (x : State) (i : ℕ) : mark.time (n,x,i) ≤ 620*(n+1) := by
  have := get_time n x i
  have := Trie.P.store_time n x.2 i ((Partition.get n x i).1+1,(Partition.get n x i).2)
  unfold mark; scalar_time; omega
theorem shift_time (n : ℕ) (x : State) (i : ℕ) (d : ℝ) : shift.time ((n,x,i),d) ≤ 810*(n+1) := by
  have := get_time n x i
  let a := Partition.get n x i
  have := Trie.P.store_time n x.2 i (a.1,a.2.1+d,a.2.2)
  unfold shift; scalar_time; unfold a at *; omega
theorem debit_time (n : ℕ) (x : State) (e : Arc) (i : ℕ) : debit.time ((n,x,e),i) ≤ 950*(n+1) := by
  have := get_time n x i
  have := view_time (n,x.1.1,i) e
  unfold debit; scalar_time; omega
theorem erase_time (n : ℕ) (x : State) (e : Arc) (i j : ℕ) :
    erase.time ((n,x,e),i,j) ≤ 2600*(n+1) := by
  have := debit_time n x e i
  have := debit_time n x e j
  have := Trie.P.store_time n x.2 i (Partition.debit n x e i).2
  have := Trie.P.store_time n (put n x.2 (Partition.debit n x e i)) j (Partition.debit n x e j).2
  unfold erase; scalar_time; simp only [Partition.debit] at *; omega
end P
end
end WM.Partition
