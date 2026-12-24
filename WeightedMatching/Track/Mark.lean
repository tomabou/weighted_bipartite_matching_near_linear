import WeightedMatching.Track.Erase
namespace WM.Track
open Route.Refine Route.Cut Finset Machine Machine.Code
open Route (Verts)
open Layer (Base SetE Arc)
open Save (Gains Shelf bill Edits)
noncomputable section

def addAt (n : ℕ) (x : State) (i j : ℕ) : Plan :=
  let a := Partition.get n x.1 i
  let b := Partition.get n x.1 j
  ((Partition.mark n x.1 i,Save.markAt i j a.1 a.2.2 b.2.2),[],[i],[])
def add (n : ℕ) (x : State) (v : ℕ) := addAt n x (cur n x v) (held n x v)
def mark (n : ℕ) (g : Gains) (x : State) (v : ℕ) := run n g x.2 (add n x v)
def shift (n : ℕ) (x : State) (v : ℕ) (d : ℝ) : Result :=
  let i := cur n x v
  let j := held n x v
  ((Partition.shift n x.1 i d,Save.transfer n x.2 v d),(([],[i,j]),[],[]))

namespace P
def addAt : Code ℝ (fun a : ℕ × State × ℕ × ℕ => Track.addAt a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  let i := arg.snd.snd.fst
  let j := arg.snd.snd.snd
  let x := arg.snd.fst.fst
  let k := arg.fst.pair (x.pair i)
  let a := k.seq Partition.P.get
  let b := (arg.fst.pair (x.pair j)).seq Partition.P.get
  let p := (i.pair (j.pair (a.fst.pair (a.snd.snd.pair b.snd.snd)))).seq Save.P.markAt
  ((k.seq Partition.P.mark).pair p).pair ((atom .nil).pair
    ((i.binary (atom .nil) .cons).pair (atom .nil)))
def add : Code ℝ (fun a : ℕ × State × ℕ => Track.add a.1 a.2.1 a.2.2) :=
  (arg.fst.pair (arg.snd.fst.pair (cur.pair held))).seq addAt
def mark : Code ℝ (fun u : Input ℕ => Track.mark u.1.1 u.1.2 u.2.1 u.2.2) :=
  (arg.fst.pair (arg.snd.fst.snd.pair ((arg.fst.fst.pair arg.snd).seq add))).seq run
def shift : Code ℝ (fun a : (ℕ × State × ℕ) × ℝ => Track.shift a.1.1 a.1.2.1 a.1.2.2 a.2) :=
  let i := arg.fst.seq cur
  let j := arg.fst.seq held
  let n := arg.fst.fst
  let x := arg.fst.snd.fst
  let u := ((n.pair (x.fst.pair i)).pair arg.snd).seq Partition.P.shift
  let y := (n.pair (x.snd.pair (arg.fst.snd.snd.pair arg.snd))).seq Save.P.transfer
  (u.pair y).pair (((atom .nil).pair (both i j)).pair ((atom .nil).pair (atom .nil)))
theorem addAt_time (n : ℕ) (x : State) (i j : ℕ) : addAt.time (n,x,i,j) ≤ 1500*(n+1) := by
  have := Partition.P.get_time n x.1 i; have := Partition.P.get_time n x.1 j
  have := Partition.P.mark_time n x.1 i
  have := Save.P.markAt_time (i,j,(Partition.get n x.1 i).1,
      (Partition.get n x.1 i).2.2,(Partition.get n x.1 j).2.2)
  unfold addAt; scalar_time; omega
theorem mark_time (n : ℕ) (g : Gains) (x : State) (v : ℕ) : mark.time ((n,g),x,v) ≤
    run.time ((n,g),x.2,Track.add n x v)+2050*(n+1) := by
  have := addAt_time n x (Track.cur n x v) (Track.held n x v)
  have := cur_time n x v; have := held_time n x v
  unfold mark add; scalar_time; omega
theorem shift_time (n : ℕ) (x : State) (v : ℕ) (d : ℝ) : shift.time ((n,x,v),d) ≤ 3100*(n+1) := by
  have := Partition.P.shift_time n x.1 (Track.cur n x v) d
  have := Save.P.transfer_time n x.2 v d
  have := cur_time n x v; have := held_time n x v
  unfold shift both; scalar_time; omega
end P

variable {B : Base} {n k N v : ℕ} {a : Scene} {p : Place} {x : State}
namespace Valid
variable (h : Valid B k n a p x) (hb : Ruler.Limits B n k N) (hv : v ∈ B.X)
include h hv
theorem located : Save.HeldBy p.c p.r v (Track.location p v) := by
  rw [h.location hv]; exact h.holder hv

include hb in
theorem add (hz : v ∉ a.Z) (hm : B.X.card ≤ 2^n) :
    Prepared B k n a p (a.mark v) p.r 1 1 (Track.add n x v) := by
  have hi := h.rows.bound hv
  have hj := h.fit hv
  simp only [Track.add,addAt,h.cur hv,h.held hv,h.rows.cap hi,h.rows.cap hj,
    h.rows.count hi,Save.mark_eq h.cache (h.located hv)]
  refine ⟨h.sub,insert_subset hv h.marks,subset_insert ..,rfl,h.rows.mark hv hz,
    Save.add_ok hb h.sub h.cache h.rows.fit h.marks hv (h.located hv),
    ?_,?_,?_,fun _ _ _ => rfl,?_,fun _ _ _ _ hh => hh,fun _ _ _ => rfl,
    by simp,by simp,le_rfl,le_rfl,le_rfl,?_⟩
  · simp [Save.onList]
  · simpa [Trie.Fits] using hi
  · simp [Save.onList]
  · intro i hu
    simp only [List.mem_singleton] at hu
    simp [Partition.data,Scene.mark,Save.countAt_insert hz,Ne.symm hu]
  · simpa only [Scene.mark,List.length_nil,Nat.add_zero,Nat.mul_one] using
      Save.risk_insert h.marks hv hm p.r

include hb in
theorem mark (hz : v ∉ a.Z) (hm : B.X.card ≤ 2^n) :
    ∃ q, Step B k n a p (a.mark v) ⟨p.r,q⟩ 1 1 (Track.mark n a.g x v)
      (P.mark.time ((n,a.g),x,v)) := by
  refine ⟨_,(h.add hb hv hz hm).step h ?_⟩
  apply le_trans (P.mark_time ..)
  simp only [Track.add,addAt,Save.bill_nil]; omega

theorem shift (d : ℝ) :
    Step B k n a p (a.shift n v d) p 1 0 (Track.shift n x v d)
      (P.shift.time ((n,x,v),d)) := by
  have hf := h.shelf.fit
  have hi := h.rows.bound hv
  have hj := h.fit hv
  simp only [Track.shift,h.cur hv,h.held hv]
  refine ⟨⟨h.rows.shift hf hv d,h.cache,h.shelf.transfer hv d,h.sub,h.marks⟩,
    ⟨⟨?_,?_,?_,?_⟩,Subset.rfl,fun _ _ _ => ⟨rfl,rfl⟩,?_,
      fun _ _ => ⟨Iff.rfl,rfl,fun _ _ he => he⟩,fun _ _ _ => rfl⟩,?_,?_⟩
  · simp [Save.onList]
  · intro i hu; simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    exact hu.elim (fun h => h ▸ hi) (fun h => h ▸ hj)
  · simp [Trie.Fits]
  · simp [Save.onList]
  · intro i hu
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hu
    have ht : Route.Tally.Fit n (fiber B.X p.r i) := fun _ hm => hf _ (fiber_sub _ _ _ hm)
    have hw : Route.Tally.Fit n (p.c i).1 := fun _ hm => hf _ ((h.cache.rows _).sub hm)
    have he : v ∉ (p.c i).1 := fun he => hu.2 ((h.located hv).2 i he)
    simp only [packet,Scene.shift,Partition.data,Save.amount_add ht (hf _ hv),Save.amount_add hw
      (hf _ hv),if_neg he,mem_fiber,if_neg (fun h : v ∈ B.X ∧ p.r v=i => hu.1 h.2.symm),add_zero]
  · have := P.shift_time n x v d
    simp only [size,localSize,small,List.length_nil,List.length_cons,Save.bill_nil,rate]; omega
  · simp [small,credit,Scene.shift]
end Valid
end
end WM.Track
