import WeightedMatching.Cable.Pins
import WeightedMatching.Delta.Programs
namespace WM.Cable
open Atlas (Chart high low)
open Layer (SetE Arc L R key)
open Scale (Vec indicator)
open Batch Finset
noncomputable section

def now (C : Chart) (i v : ℕ) := C.key i (C.here i v)
def past (C : Chart) (i v : ℕ) := C.key i (Track.location (C.p i) v)
def group (u v x y : ℕ) := pair (cur u) (cur v) ++ pair (held x) (held y)
def block (C : Chart) (e : Arc) (i : ℕ) :=
  group (now C i (L e)) (now C i (R e)) (past C i (L e)) (past C i (R e))
def line (C : Chart) (b : Vec ℕ) (e : Arc) :=
  pin fixed (Atlas.cost e-(b (L e)-b (R e)))::flat C.h (block C e)
def edge (C : Chart) (b : Vec ℕ) (e : Arc) :=
  if e ∈ C.a.H then line C b e else copies (key e)
def room (w n : ℕ) := Atlas.next n+3≤w

variable {C K : Chart} {u v i j w n : ℕ} {e : Arc} {b : Vec ℕ}
theorem location (h : C.Sound) (hi : i<C.h) (_hv : v ∈ C.B.X) :
    Save.HeldBy (C.p i).c (C.here i) v (Track.location (C.p i) v) := by
  rw [Track.location]; split
  · next he =>
    refine ⟨.inr (Classical.choose_spec he),?_⟩
    intro j hj
    exact by_contra fun hn => disjoint_left.mp ((h.cache _ hi).sep _ _ hn) hj (Classical.choose_spec he)
  · next he => exact ⟨.inl rfl,fun j hj => False.elim (he ⟨j,hj⟩)⟩

theorem loc_fit (h : C.Sound) (hi : i<C.h) (hv : v ∈ C.B.X) :
    Track.location (C.p i) v<2^C.n := by
  rcases (location h hi hv).1 with he|he
  · rw [he]; exact h.fit hi hv
  · exact h.names _ hi _ (((h.cache _ hi).rows _).host he |>.name h.marks)

theorem loc_mem (h : C.Sound) (hi : i<C.h) (hv : v ∈ C.B.X) (j : ℕ) :
    v ∈ C.past i j ↔ C.active i j ∧ Track.location (C.p i) v=j := by
  rw [Chart.past_mem,Chart.current_mem]
  obtain ⟨ha,hb⟩ := location h hi hv
  constructor
  · rintro ⟨hl,hv|hm⟩
    · exact ⟨hl,ha.elim (fun he => he.trans hv.2)
        (fun hm => False.elim (((h.cache _ hi).rows _).free _ hm (hv.2.symm ▸ hl)))⟩
    exact ⟨hl,(hb _ hm).symm⟩
  · rintro ⟨hl,rfl⟩; exact ⟨hl,ha.imp_left fun he => ⟨hv,he.symm⟩⟩

theorem now_mem (h : C.Sound) (hi : i<C.h) (hv : v ∈ C.B.X) : now C i v ∈ C.nodes :=
  Chart.key_mem hi (h.fit hi hv)
theorem past_mem (h : C.Sound) (hi : i<C.h) (hv : v ∈ C.B.X) : past C i v ∈ C.nodes :=
  Chart.key_mem hi (loc_fit h hi hv)
theorem length_block (C : Chart) (e : Arc) (i : ℕ) : (block C e i).length=4 := by simp [block,group]
theorem length_line (C : Chart) (b : Vec ℕ) (e : Arc) : (line C b e).length=width C.h := by
  simp [line,flat,List.length_flatMap,length_block,width,Nat.mul_comm]
theorem equal {l : Notify.Log} (hf : Notify.Frame C K l) (hh : K.h=C.h) (hn : K.n=C.n)
    (hl : L e ∈ C.B.X) (hr : R e ∈ C.B.X) (hx : L e ∉ l.1) (hy : R e ∉ l.1) (b : Vec ℕ) :
    line K b e=line C b e := by
  rw [line,line,hh,flat,flat]
  congr 1
  apply List.flatMap_congr
  intro i hi
  obtain ⟨h1,h2⟩ := hf.owner _ hl hx i (List.mem_range.mp hi)
  obtain ⟨h3,h4⟩ := hf.owner _ hr hy i (List.mem_range.mp hi)
  simp only [block,now,past,h1,h2,h3,h4,Chart.key,hn]

end
end WM.Cable
