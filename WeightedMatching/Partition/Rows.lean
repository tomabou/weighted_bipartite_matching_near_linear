import WeightedMatching.Partition.Marks

/-! A row at the current partition stores the mark count, the sum of
gains and the boundary capacity. Absent names have zero rows. -/
namespace WM.Partition
open Route.Refine Route.Cut Finset Machine Machine.Code
open Trie (T lookup put)
open Route (Verts)
open Route.Patch (only)
open Layer (Base SetE Arc L R)
open Save (Gains countAt amount cut)
noncomputable section

abbrev Row := ℕ × ℝ × ℝ
abbrev Table := T Row
abbrev State := (Labels × Directory) × Table
def get (n : ℕ) (x : State) (i : ℕ) := lookup n x.2 i (0,0,0)
def own (n : ℕ) (x : State) (v : ℕ) := Route.Refine.read n x.1.1 v
def sample (n : ℕ) (x : State) (i : ℕ) := Route.Tally.index (row n x.1.2 i)
def data (B : Base) (n : ℕ) (H : SetE) (Z : Verts) (r : Owners) (g : Gains) (i : ℕ) : Row :=
  (countAt Z r i,amount n g (fiber B.X r i),cut B H r i)
structure Rep (B : Base) (n : ℕ) (H : SetE) (Z : Verts) (r : Owners) (g : Gains) (x : State) : Prop where
  labels : LabelsOK n B.X r x.1.1
  index : Index n B.X r x.1.2
  fit : Route.Tally.Fit n (names B.X r)
  rows : ∀ i < 2^n, get n x i=data B n H Z r g i

def start (n : ℕ) (g : Gains) (i : ℕ) (vs : List ℕ) : State :=
  ((assign n .empty i vs,single n i vs),put n .empty (i,0,Save.sum n g vs,0))

variable {B : Base} {n i v : ℕ} {H : SetE} {Z : Verts} {r : Owners} {g : Gains}
  {x : State} {vs : List ℕ}

theorem Rep.own (h : Rep B n H Z r g x) (hv : v ∈ B.X) : Partition.own n x v=r v := h.labels _ hv
theorem Rep.sample (h : Rep B n H Z r g x) (hi : i ∈ names B.X r) :
    Partition.sample n x i ∈ fiber B.X r i := by
  have ha := h.index _ hi
  have hp := count_pos hi
  obtain ⟨ht,hm⟩ := ha.toValid.index (by rw [TallyOne ha]; exact hp)
  by_contra hh
  rw [ha.absent ht hh] at hm; exact Nat.lt_irrefl _ hm
theorem Rep.bound (h : Rep B n H Z r g x) (hv : v ∈ B.X) : r v < 2^n := h.fit _ (name r hv)
theorem Rep.count (h : Rep B n H Z r g x) (hi : i<2^n) : (get n x i).1=countAt Z r i := by
  rw [h.rows _ hi]; rfl
theorem Rep.cap (h : Rep B n H Z r g x) (hi : i<2^n) : (get n x i).2.2=cut B H r i := by
  rw [h.rows _ hi]; rfl

theorem start_ok (hs : H ⊆ B.E) (hf : Route.Tally.Fit n B.X) (hi : i<2^n)
    (hu : vs.Nodup) (he : vs.toFinset=B.X) (g : Gains) :
    Rep B n H ∅ (only i) g (start n g i vs) := by
  have hv : Trie.Fits n vs := fun _ hw => hf _ (he ▸ List.mem_toFinset.mpr hw)
  refine ⟨?_,?_,?_,?_⟩
  · intro v hm
    have hl := List.mem_toFinset.mp (he.symm ▸ hm : v ∈ vs.toFinset)
    simp only [start,read_assign hv (hf _ hm),if_pos hl,only]
  · rw [← he]; exact index_single hv _
  · intro j hj; obtain ⟨_,_,rfl⟩ := mem_names.mp hj; exact hi
  · intro j hj
    simp only [start,get,Route.Panel.lookup_put _ _ _ hi hj,data,cut_constant hs,
      Save.sum_eq _ _ hu,he]
    by_cases hh : j=i
    · subst j; simp [countAt,fiber,only]
    · simp [hh,Ne.symm hh,countAt,amount,fiber,only,lookup]

namespace P
def get : Code ℝ (fun a : ℕ × State × ℕ => Partition.get a.1 a.2.1 a.2.2) :=
  ((arg.fst.pair (arg.snd.fst.snd.pair arg.snd.snd)).seq Trie.P.get).binary
    ((atom .zeroI).pair ((atom .zero).pair (atom .zero))) .getD
def own : Code ℝ (fun a : ℕ × State × ℕ => Partition.own a.1 a.2.1 a.2.2) :=
  (arg.fst.pair (arg.snd.fst.fst.fst.pair arg.snd.snd)).seq Route.Refine.P.read
def sample : Code ℝ (fun a : ℕ × State × ℕ => Partition.sample a.1 a.2.1 a.2.2) :=
  ((arg.fst.pair (arg.snd.fst.fst.snd.pair arg.snd.snd)).seq Route.Refine.P.row).seq Route.Tally.P.index
def start : Code ℝ (fun a : (ℕ × Gains) × ℕ × List ℕ => Partition.start a.1.1 a.1.2 a.2.1 a.2.2) :=
  let n := arg.fst.fst
  let i := arg.snd.fst
  let vs := arg.snd.snd
  let s := (n.pair ((atom .empty).pair arg.snd)).seq Route.Refine.P.assign
  let t := (n.pair arg.snd).seq Route.Refine.P.single
  let a := (atom .zeroI).pair (((arg.fst.pair vs).seq Save.P.sum).pair (atom .zero))
  (s.pair t).pair ((n.pair ((atom .empty).pair (i.pair a))).seq Trie.P.store)
theorem get_time (n : ℕ) (x : State) (i : ℕ) : get.time (n,x,i) ≤ 151*n+90 := by
  have := Trie.P.get_time (W:=ℝ) n i x.2; unfold get; scalar_time; omega
theorem own_time (n : ℕ) (x : State) (v : ℕ) : own.time (n,x,v) ≤ 151*n+90 := by
  have := Route.Refine.P.read_time n x.1.1 v; unfold own; scalar_time; omega
theorem sample_time (n : ℕ) (x : State) (i : ℕ) : sample.time (n,x,i) ≤ 151*n+120 := by
  have := Route.Refine.P.row_time n x.1.2 i; unfold sample Route.Tally.P.index Trie.P.summary Trie.P.openCell; scalar_time; omega
theorem start_time (n : ℕ) (g : Gains) (i : ℕ) (vs : List ℕ) :
    start.time ((n,g),i,vs) ≤ 1600*(n+1)*(vs.length+1) := by
  have := Route.Refine.P.assign_time n .empty i vs
  have := Route.Refine.P.single_time n i vs
  have := Save.P.sum_time n g vs
  have := Trie.P.store_time n .empty i ((0,Save.sum n g vs,0) : Row)
  unfold start; scalar_time; ring_nf at *; omega
end P
end
end WM.Partition
