import WeightedMatching.Cable.Commands
namespace WM.Cable.P
open Machine Machine.Code
open Oracle (Arcs Datum)
open Save (Gains)
noncomputable section

def price : Code ℝ (fun a : (ℕ × Oracle.Leaf) × Datum => (a.1.1,Cable.out a.2.1,a.2.2.1)) :=
  arg.fst.fst.pair ((arg.snd.fst.seq out).pair arg.snd.snd.fst)
def cut : Code ℝ (fun a : (ℕ × Oracle.Leaf) × Datum => (a.1.1,Cable.out a.2.1,a.2.2.2)) :=
  arg.fst.fst.pair ((arg.snd.fst.seq out).pair arg.snd.snd.snd)
def leaf : Code ℝ (fun a : ℕ × Oracle.Leaf => Cable.leaf a.1 a.2) :=
  arg.snd.fst.pair ((arg.snd.snd.map price).pair (arg.snd.snd.map cut))
def bottom : Code ℝ (fun a : (ℕ × ℕ) × Gains × Arcs => Cable.bottom a.1.1 a.1.2 a.2.1 a.2.2) :=
  (arg.fst.snd.pair ((arg.fst.fst.pair arg.snd).seq Oracle.P.leaf)).seq leaf

theorem leaf_time (d : ℕ) (a : Oracle.Leaf) :
    leaf.time (d,a) ≤ 220*a.2.length+40 := by
  have hp := map_le (arg (Γ:=ℕ × Oracle.Leaf)).snd.snd price (d,a) 60
    (fun x _ => by have := out_time x.1; unfold price; scalar_time; omega)
  have hc := map_le (arg (Γ:=ℕ × Oracle.Leaf)).snd.snd cut (d,a) 60
    (fun x _ => by have := out_time x.1; unfold cut; scalar_time; omega)
  simp only [leaf,arg,fst,snd,time_pair,time_seq,time_atom,WM.Machine.Op.steps] at *; omega
theorem bottom_time {n k : ℕ} {E : Layer.SetE} {l : Arcs} (h : Atlas.Regular n k E)
    (hl : Oracle.Lists E l) (g : Gains) (d : ℕ) :
    bottom.time ((n,d),g,l) ≤ 52000*(n+1)*(l.length+1)^3 := by
  have := Oracle.P.leaf_time h hl g
  have hh := leaf_time d (Oracle.leaf n g l)
  have he : (Oracle.leaf n g l).2.length=l.length := by simp [Oracle.leaf]
  rw [he] at hh; unfold bottom; scalar_time; ring_nf at *; omega

end
end WM.Cable.P
