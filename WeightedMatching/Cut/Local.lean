import WeightedMatching.Cut.Focus

namespace WM.Route.Cut
open Machine Machine.Code Trie
noncomputable section

abbrev Local := (Settings × State × T ℕ) × ℕ × ℕ

def focus (a : Settings × State × T ℕ) :=
  let u := region a.1 a.2.1
  Scan.pack a.1 a.2.1 a.2.2 u (gather a.1 u)
def localSide (a : Local) := Scan.run ((focus a.1,a.2),true)

namespace P

def region : Code ℝ (fun a : Settings × State => Cut.region a.1 a.2) :=
  (arg.fst.fst.fst.pair (arg.snd.seq Route.P.journal)).seq (Trie.P.unique arg)

def listRows : Code ℝ (fun a : Settings × List ℕ => Cut.listRows a.1 a.2) :=
  arg.snd.flatMap ((arg.fst.fst.pair arg.snd).seq Route.P.row)

def extract : Code ℝ (fun a : Settings × List ℕ => Cut.extract a.1 a.2) :=
  (listRows.filter ((arg.fst.fst.pair arg.snd).seq Route.P.live)).map arg.snd.fst

def gather : Code ℝ (fun a : Settings × List ℕ => Cut.gather a.1 a.2) :=
  (arg.fst.fst.fst.pair extract).seq (Trie.P.unique arg.fst)

def focus : Code ℝ Cut.focus :=
  ((arg.fst.pair arg.snd.fst).seq region).extend
    ((arg.fst.fst.pair ((arg.fst.snd.fst.seq Route.P.rows).pair arg.fst.snd.snd)).pair
      (arg.snd.pair ((arg.fst.fst.pair arg.snd).seq gather)))

def localSide : Code ℝ Cut.localSide :=
  (((arg.fst.seq focus).pair arg.snd).pair (atom (.flag true))).seq Scan.P.run

theorem region_time (x : Settings) (s : State) :
    region.time (x,s) ≤ (382*bits x+217)*(journal s).length+40 := by
  have := Trie.P.unique_time (A := ℕ) arg (c := 1) (by intro; exact le_rfl) (bits x) (journal s)
  unfold region Route.P.journal; scalar_time
  simp only [arg,journal,bits] at *; ring_nf at *; omega

theorem listRows_time (x : Settings) (u : List ℕ) :
    listRows.time (x,u) ≤ (151*bits x+140)*u.length+9+38*(Cut.listRows x u).length := by
  apply le_trans (flatMap_pay _ _ _ (151*bits x+90) 0 ?_)
  · scalar_time; rw [show (fun a => row x a) = row x by rfl,← Cut.listRows]
    simp only [Nat.add_mul]; omega
  · intro v _
    have := Route.P.row_time x v
    scalar_time; omega

theorem extract_time (x : Settings) (u : List ℕ) :
    extract.time (x,u) ≤ (151*bits x+140)*u.length+21+
      (151*bits x+320)*(Cut.listRows x u).length := by
  have := listRows_time x u
  apply le_trans (map_le _ _ _ 5 (by intros; scalar_time; omega))
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (filter_le _ _ _ (151*bits x+180) ?_) _) _)
  · have := List.length_filter_le (fun e => live x e) (Cut.listRows x u)
    dsimp only; simp only [Nat.add_mul] at *; omega
  · intro d _
    have := Route.P.live_time x d
    scalar_time; omega

theorem gather_time (x : Settings) (u : List ℕ) :
    gather.time (x,u) ≤ 600*(bits x+1)*(u.length+(Cut.listRows x u).length+1) := by
  have := extract_time x u
  have hu := Trie.P.unique_time (A := Edge) arg.fst (c := 3) (by intros; scalar_time; omega)
    (bits x) (Cut.extract x u)
  have hh : (Cut.extract x u).length ≤ (Cut.listRows x u).length := by
    rw [Cut.extract,List.length_map]; exact List.length_filter_le _ _
  have := Nat.mul_le_mul_left (382*bits x+215+2*3) hh
  unfold gather; scalar_time
  simp only [arg,fst,bits] at *; ring_nf at *; omega

theorem focus_time (x : Settings) (s : State) (w : T ℕ) :
    focus.time (x,s,w) ≤ 750*(bits x+1)*
      ((journal s).length+(Cut.region x s).length+(Cut.listRows x (Cut.region x s)).length+1) := by
  have := region_time x s
  have := gather_time x (Cut.region x s)
  unfold focus Route.P.rows; scalar_time; ring_nf at *; omega

theorem localSide_time {x : Settings} {V : Verts} {E : Edges} {l : Source} {t : Slots}
    {s : State} (g : Layout x V E) (h : Ok x V E l t s)
    (hp : ∀ v ∈ V, 0 < free x t v) (hd : ∀ v ∈ V, (row x v).length ≤ free x t v)
    (w : T ℕ) (b R : ℕ) :
    localSide.time ((x,s,w),b,R) ≤ 750*(bits x+1)*(journal s).length+
      4000*(bits x+1)*(l.length+1)*(R+1) := by
  have hh : (Cut.gather x (Cut.region x s)).length ≤ l.length := by
    have hf : Bounded (bits x) Prod.fst (Cut.extract x (Cut.region x s)) := by
      intro e he
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
      obtain ⟨ha,hb⟩ := List.mem_filter.mp hd
      obtain ⟨v,hv,hh⟩ := List.mem_flatMap.mp ha
      exact g.edge _ (g.incident v (region_in g h (List.mem_toFinset.mpr hv)) _ hh hb).1
    apply (unique_sub hf).length_le.trans
    rw [Cut.extract,List.length_map]
    exact (List.length_filter_le _ _).trans (region_rows g h hd)
  have ht := focus_time x s w
  have hr := Scan.P.run_time ((Cut.focus (x,s,w),b,R),true)
  have := Nat.mul_le_mul_left (750*(bits x+1)) (Nat.add_le_add (region_length g h hp) (region_rows g h hd))
  have := Nat.mul_le_mul_right (R+1) (Nat.mul_le_mul_left (1200*(bits x+1))
    (Nat.add_le_add_right (Nat.add_le_add (region_length g h hp) hh) 1))
  unfold localSide; scalar_time
  simp only [Scan.scale,Cut.focus,Scan.pack] at hr ⊢
  ring_nf at *
  omega
end P
end
end WM.Route.Cut
