import WeightedMatching.Track.Run
namespace WM.Track
open Route.Refine Route.Cut Finset Machine Machine.Code
open Route (Verts)
open Layer (Base SetE Arc L R)
open Save (Gains Shelf bill Edits)
noncomputable section

abbrev Input (A : Type) := (ℕ × Gains) × State × A
def Scene.erase (a : Scene) (e : Arc) : Scene := ⟨a.H.erase e,a.Z,a.g⟩
def Scene.mark (a : Scene) (v : ℕ) : Scene := ⟨a.H,insert v a.Z,a.g⟩
def Scene.shift (a : Scene) (n v : ℕ) (d : ℝ) : Scene := ⟨a.H,a.Z,Save.addGain n a.g v d⟩
def cur (n : ℕ) (x : State) (v : ℕ) := Partition.own n x.1 v
def held (n : ℕ) (x : State) (v : ℕ) := Save.owner (Save.tag n x.2 v) (cur n x v)
def removeAt (n : ℕ) (x : State) (e : Arc) (i j : ℕ) : Plan :=
  let y := Partition.erase n x.1 e i j
  let a := Partition.get n y i
  let b := Partition.get n y j
  let u := Save.entry n x.2 i
  let v := Save.entry n x.2 j
  ((y,Save.removeAt i j a.2.2 u.2.2 b.2.2 v.2.2),[],[i,j],[])
def remove (n : ℕ) (x : State) (e : Arc) :=
  removeAt n x e (cur n x (L e)) (cur n x (R e))
def erase (n : ℕ) (g : Gains) (x : State) (e : Arc) := run n g x.2 (remove n x e)

namespace P
def cur : Code ℝ (fun a : ℕ × State × ℕ => Track.cur a.1 a.2.1 a.2.2) :=
  (arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd)).seq Partition.P.own
def held : Code ℝ (fun a : ℕ × State × ℕ => Track.held a.1 a.2.1 a.2.2) :=
  (((arg.fst.pair (arg.snd.fst.snd.pair arg.snd.snd)).seq Save.P.tag).pair cur).seq Save.P.owner
def both {A : Type} {i j : A → ℕ} (p : Code ℝ i) (q : Code ℝ j) :
    Code ℝ (fun x => [i x,j x]) := p.binary (q.binary (atom .nil) .cons) .cons
abbrev CutIn := (ℕ × State × Arc) × ℕ × ℕ
def removeAt : Code ℝ (fun a : CutIn => Track.removeAt a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2) :=
  let n := arg.fst.fst
  let x := arg.fst.snd.fst
  let i := arg.snd.fst
  let j := arg.snd.snd
  let y := ((n.pair (x.fst.pair arg.fst.snd.snd)).pair (i.pair j)).seq Partition.P.erase
  let a := (n.pair (y.pair i)).seq Partition.P.get
  let b := (n.pair (y.pair j)).seq Partition.P.get
  let u := (n.pair (x.snd.pair i)).seq Save.P.entry
  let v := (n.pair (x.snd.pair j)).seq Save.P.entry
  let z := i.pair (j.pair (a.snd.snd.pair (u.snd.snd.pair (b.snd.snd.pair v.snd.snd))))
  (y.pair (z.seq Save.P.removeAt)).pair ((atom .nil).pair ((both i j).pair (atom .nil)))
def remove : Code ℝ (fun u : ℕ × State × Arc => Track.remove u.1 u.2.1 u.2.2) :=
  let i := (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.seq Layer.P.lhs))).seq cur
  let j := (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.seq Layer.P.rhs))).seq cur
  (i.pair j).extend removeAt
def erase : Code ℝ (fun u : Input Arc => Track.erase u.1.1 u.1.2 u.2.1 u.2.2) :=
  (arg.fst.pair (arg.snd.fst.snd.pair ((arg.fst.fst.pair arg.snd).seq remove))).seq run

theorem cur_time (n : ℕ) (x : State) (v : ℕ) : cur.time (n,x,v) ≤ 151*n+110 := by
  have := Partition.P.own_time n x.1 v; unfold cur; scalar_time; omega
theorem held_time (n : ℕ) (x : State) (v : ℕ) : held.time (n,x,v) ≤ 330*(n+1) := by
  have := cur_time n x v
  have := Save.P.tag_time n x.2 v
  have := Save.P.owner_time (Save.tag n x.2 v) (Track.cur n x v)
  unfold held; scalar_time; omega
theorem removeAt_time (n : ℕ) (x : State) (e : Arc) (i j : ℕ) :
    removeAt.time ((n,x,e),i,j) ≤ 9300*(n+1) := by
  let y := Partition.erase n x.1 e i j
  have := Partition.P.erase_time n x.1 e i j
  have := Partition.P.get_time n y i
  have := Partition.P.get_time n y j
  have := Save.P.entry_time n x.2 i
  have := Save.P.entry_time n x.2 j
  have := Save.P.removeAt_time (i,j,(Partition.get n y i).2.2,
    (Save.entry n x.2 i).2.2,(Partition.get n y j).2.2,(Save.entry n x.2 j).2.2)
  unfold removeAt both; scalar_time; unfold y at *; omega
theorem erase_time (n : ℕ) (g : Gains) (x : State) (e : Arc) : erase.time ((n,g),x,e) ≤
    run.time ((n,g),x.2,Track.remove n x e)+11000*(n+1) := by
  have := removeAt_time n x e (Track.cur n x (L e)) (Track.cur n x (R e))
  have := cur_time n x (L e)
  have := cur_time n x (R e)
  unfold erase; scalar_time
  unfold remove Layer.P.lhs Layer.P.rhs; scalar_time
  simp only [Track.remove,L,R,src,dst] at *; omega
end P

variable {B : Base} {n k N v : ℕ} {a : Scene} {p : Place} {x : State} {e : Arc}
theorem Valid.cur (h : Valid B k n a p x) (hv : v ∈ B.X) : Track.cur n x v=p.r v := h.rows.own hv
theorem Valid.held (h : Valid B k n a p x) (hv : v ∈ B.X) : Track.held n x v=Track.location p v := by
  rw [Track.held,h.cur hv,h.location hv]

theorem Valid.remove (h : Valid B k n a p x) (hb : Ruler.Limits B n k N) (he : e ∈ a.H) :
    Prepared B k n a p (a.erase e) p.r 1 0 (Track.remove n x e) := by
  obtain ⟨hv,hw⟩ := B.ends _ (h.sub he)
  have hi := h.rows.bound hv
  have hj := h.rows.bound hw
  have hx := h.rows.erase h.sub he
  simp only [Track.remove,h.cur hv,h.cur hw,removeAt,hx.cap hi,hx.cap hj,h.shelf.cost hi,h.shelf.cost hj]
  refine ⟨(erase_subset ..).trans h.sub,h.marks,Subset.rfl,rfl,hx,
    Save.delete_ok hb h.sub h.cache h.rows.fit he,?_,?_,?_,fun _ _ _ => rfl,?_,
    fun _ _ _ _ hh => hh,fun _ _ _ => rfl,le_rfl,by simp,le_rfl,le_rfl,le_rfl,le_rfl⟩
  · simp [Save.onList]
  · intro i hu; simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    exact hu.elim (fun h => h ▸ hi) (fun h => h ▸ hj)
  · simp [Save.onList]
  · intro i hu
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hu
    simp only [Partition.data,Scene.erase,Save.erase_cut h.sub he p.r hu.1 hu.2]

theorem Valid.erase (h : Valid B k n a p x) (hb : Ruler.Limits B n k N) (he : e ∈ a.H) :
    ∃ q, Step B k n a p (a.erase e) ⟨p.r,q⟩ 1 0 (Track.erase n a.g x e)
      (P.erase.time ((n,a.g),x,e)) := by
  refine ⟨_,(h.remove hb he).step h ?_⟩
  apply le_trans (P.erase_time ..)
  simp only [Track.remove,removeAt,Save.bill_nil]; omega
end
end WM.Track
