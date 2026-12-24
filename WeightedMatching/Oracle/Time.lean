import WeightedMatching.Oracle.Tail
namespace WM.Oracle.P
open Machine Machine.Code
open Layer (Arc SetE)
open Save (Gains)
noncomputable section

abbrev Request := ℕ × Gains × Arcs
def charges : Code ℝ (fun a : (ℕ × Gains) × List ℕ => Oracle.charges a.1.1 a.1.2 a.2) :=
  arg.snd.map (arg.snd.pair ((arg.fst.fst.fst.pair (arg.fst.fst.snd.pair arg.snd)).seq Gain.P.price))
def bottom : Code ℝ (fun a : Request => Oracle.bottom a.1 a.2.1 a.2.2) :=
  let vs := (arg.fst.pair arg.snd.snd).seq sites
  let g := ((arg.fst.pair arg.snd.fst).pair vs).seq charges
  (arg.snd.snd.pair g).seq Tree.P.solve
def report : Code ℝ Oracle.report :=
  arg.snd.fst.pair (arg.snd.snd.snd.fst.pair (arg.snd.snd.snd.snd.pair (atom .none)))
def datum : Code ℝ (fun a : Output × Arc => Oracle.datum a.1 a.2) :=
  let u := (arg.fst.fst.pair arg.snd).seq Tree.P.dropAt
  let v := (arg.fst.snd.snd.fst.pair arg.snd).seq Tree.P.dropAt
  arg.snd.fst.fst.pair ((arg.snd.fst.snd.snd.snd.binary u .minus).pair v)
def collect : Code ℝ (fun a : Output × Arcs => a.2.map (Oracle.datum a.1)) :=
  arg.snd.map ((arg.fst.fst.pair arg.snd).seq datum)
def leaf : Code ℝ (fun a : Request => Oracle.leaf a.1 a.2.1 a.2.2) :=
  bottom.extend ((arg.snd.seq report).pair ((arg.snd.pair arg.fst.snd.snd).seq collect))

theorem charges_time (n : ℕ) (g : Gains) (vs : List ℕ) :
    charges.time ((n,g),vs) ≤ 240*(n+1)*vs.length+10 := by
  unfold charges; apply le_trans (map_le _ _ _ (216*n+145) ?_)
  · scalar_time; ring_nf; omega
  · intro u _; have := Gain.P.price_time n g u; scalar_time; omega

variable {l : Arcs} {E : SetE} {n k : ℕ}
theorem bottom_time (h : Atlas.Regular n k E) (hl : Lists E l) (g : Gains) :
    bottom.time (n,g,l) ≤ 50000*(n+1)*(l.length+1)^3 := by
  have hs := (scope h hl).bound
  rw [← hl.length] at hs
  have := sites_time n l
  have := (charges_time n g (Oracle.sites n l)).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) 10)
  have hk := Tree.P.solve_time (l,Oracle.charges n g (Oracle.sites n l))
  have hu : Tree.size (l,Oracle.charges n g (Oracle.sites n l)) ≤ 3*l.length+2 := by
    simp only [Tree.size,Oracle.charges,List.length_map]; omega
  have := hk.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 3))
  clear hk hu; unfold bottom; scalar_time; ring_nf at *; omega
theorem datum_time (o : Output) (e : Arc) :
    datum.time (o,e) ≤ 68*(o.1.length+o.2.2.1.length)+210 := by
  have := Tree.P.dropAt_time o.1 e; have := Tree.P.dropAt_time o.2.2.1 e
  unfold datum; scalar_time; omega
theorem collect_time (h : Atlas.Regular n k E) (hl : Lists E l) (g : Gains) :
    collect.time (Oracle.bottom n g l,l) ≤ 650*(l.length+1)^2 := by
  obtain ⟨hu,hv⟩ := output_length h hl g
  unfold collect; apply le_trans (map_le _ _ _ (544*l.length+380) ?_)
  · scalar_time; ring_nf; omega
  · intro e _; have := datum_time (Oracle.bottom n g l) e; scalar_time; omega
theorem leaf_time (h : Atlas.Regular n k E) (hl : Lists E l) (g : Gains) :
    leaf.time (n,g,l) ≤ 51000*(n+1)*(l.length+1)^3 := by
  have := bottom_time h hl g
  have := collect_time h hl g
  unfold leaf report; scalar_time; ring_nf at *; omega
end
end WM.Oracle.P
