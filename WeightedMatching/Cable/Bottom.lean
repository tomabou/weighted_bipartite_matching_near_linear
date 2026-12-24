import WeightedMatching.Cable.Query
namespace WM.Cable
open Atlas (Chart net)
open Layer (SetE Arc)
open Scale (Vec)
open Finset Batch Lift
open Oracle (Arcs Lists)
noncomputable section

def direct (d : ℕ) (x : Vec Arc) (l : Arcs) : Wave := l.map fun e => (d,axis e,x e)
def leaf (d : ℕ) (a : Oracle.Leaf) : Output :=
  (a.1,a.2.map (fun x => (d,out x.1,x.2.1)),a.2.map (fun x => (d,out x.1,x.2.2)))
def bottom (n d : ℕ) (g : Save.Gains) (l : Arcs) := leaf d (Oracle.leaf n g l)

variable {n d k w m t : ℕ} {E : SetE} {l : Arcs} {g : Save.Gains} {x : Vec Arc} {r : ℝ}
theorem direct_legal (hw : room w n) (hd : d≤m) (h : Atlas.Regular n k E)
    (hl : Lists E l) (x : Vec Arc) : Legal w d m (direct d x l) := by
  intro p hp; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  exact ⟨le_rfl,hd,hw.out_lt (h.data _ (hl.mem.mp he)).short⟩
theorem direct_decode (hl : Lists E l) (b d : ℕ) (s : Scene) (x : Vec Arc) (i : ℕ) :
    decode b d s (direct d x l) i=∑ e ∈ E, impulse (axis e) (x e) i := by
  rw [direct,decode,List.map_map,← List.sum_toFinset _ hl.unique,hl.exact,sum_apply]
  exact sum_congr rfl fun e _ => congrFun (here b d s (axis e) (x e)) i
theorem direct_correct (hk : Atlas.Keyed E) (hl : Lists E l) (b d : ℕ) (s : Scene)
    (hx : Scale.norm E Prod.snd x≤r) : Served E x r (decode b d s (direct d x l)) := by
  constructor
  · intro i hi; rw [direct_decode hl]
    exact sum_eq_zero fun e he => if_neg (Ne.symm (hi _ he))
  · refine motion_congr (Motion.direct (G:=net E) (x:=x) hx) ?_
    intro e he; change e ∈ E at he; rw [read,direct_decode hl,sum_eq_single_of_mem e he]
    · exact if_pos rfl
    · intro f hf hn; exact if_neg (fun hh => hn (axis_inj hk hf he hh))

theorem bottom_length (n d : ℕ) (g : Save.Gains) (l : Arcs) :
    length (bottom n d g l)=2*l.length := by simp [length,bottom,leaf,Oracle.leaf,two_mul]
theorem bottom_correct (hw : room w n) (hd : d≤m) (h : Atlas.Regular n k E)
    (hl : Lists E l) (hg : Oracle.Asked E n g) (ht : E.card≤t) (b : ℕ) (s : Scene) :
    ∃ q, Oracle.Reply E n g t q (bottom n d g l).1 ∧ Delivers b w d m s E q (bottom n d g l) := by
  obtain ⟨q,hr,_,he⟩ := Oracle.leaf_correct h hl hg ht
  refine ⟨q,hr,?_⟩
  rw [bottom,leaf,he]
  simp only [List.map_map]
  exact ⟨direct_legal hw hd h hl ((net E).res q.p),direct_legal hw hd h hl (Atlas.ends.B q.d),
    direct_correct h.keys hl b d s (x:=(net E).res q.p) hr.oracle.price.upper,
    direct_correct h.keys hl b d s (x:=Atlas.ends.B q.d) hr.oracle.cut.upper⟩

end
end WM.Cable
