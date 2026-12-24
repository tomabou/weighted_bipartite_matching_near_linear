import WeightedMatching.Panel.Inject
namespace WM.Route.Panel
open Cut Repair Tally Trie Finset

structure Core (p : Rule) (V : Verts) (E : Edges) (m : Mass) (s : Scene) : Prop where
  law : Repair.law s = p
  table : Rep (bitsOf p) s.2 V m
  graph : Graph (Repair.graph s) V E
  setup : (Repair.graph s).1 = (bitsOf p,2*radius p,cap p,false)
  positive : ∀ v ∈ V, 0 < m v
  rows : ∀ v ∈ V, (row (Repair.graph s) v).length ≤ m v
  measure : ∀ v ∈ V, lookup (bitsOf p) (Repair.weight s) v 1 = m v
  slots : ∀ v ∈ V, free (Repair.graph s) (reserve s) v = m v

abbrev Part := Repair.Task
def Valid (p : Rule) (d : ℕ) (V : Verts) (E : Edges) (m : Mass) (x : Part) :=
  Core p V E m x.1 ∧ Sound p V E m d x.2
def balance (p : Rule) (g d : ℕ) (x : Part) := pay p g d x.2
def initScene (p : Rule) : Scene := ((p,start p,.empty,.empty),Tally.zero)
def init (d : ℕ) (p : Rule) : Part := (initScene p,newStack d Tally.zero)
def increase (m : Mass) (v i : ℕ) : Mass := fun u => m u + if u=v then i else 0
def addOne (m : Mass) (v : ℕ) : Mass := fun u => if u=v then 1 else m u
def endpoints (m : Mass) (e : Edge) := increase (increase m e.2.1 1) e.2.2 1

def setGraph (s : Scene) (x : Settings) : Scene := ((law s,x,s.1.2.2),s.2)
def write (s : Scene) (v i b : ℕ) (u : List ℕ) : Scene :=
  ((law s,graph s,put (width s) (reserve s) (v,u),put (width s) (Repair.weight s) (v,b)),
    bump (width s) s.2 v i)

def fresh (s : Scene) (v : ℕ) := setGraph (write s v 1 1 [0]) (create (Repair.graph s) v)
def boost (s : Scene) (v i : ℕ) :=
  write s v i (val (width s) s.2 v+i) (List.replicate i 0 ++ slots (Repair.graph s) (reserve s) v)
def spawn (x : Part) (v : ℕ) : Part := (fresh x.1 v,Repair.raise (width x.1) x.2 v 1)
def grow (x : Part) (v i : ℕ) : Part := (boost x.1 v i,Repair.raise (width x.1) x.2 v i)
def delete (x : Part) (e : Edge) : Part :=
  (setGraph x.1 (remove (Repair.graph x.1) e),removeEdge (width x.1) x.2 e)
def connect (x : Part) (e : Edge) : Part :=
  (setGraph x.1 (inject (Repair.graph x.1) e),insertEdge (width x.1) x.2 e)
def link (x : Part) (e : Edge) := connect (grow (grow x e.2.1 1) e.2.2 1) e

variable {p : Rule} {V U : Verts} {E : Edges} {m m' : Mass} {v i j d g : ℕ}
  {x : Part} {e : Edge} {s : Scene}

theorem Core.index (h : Core p V E m s) : bits (Repair.graph s) = bitsOf p :=
  congrArg Prod.fst h.setup
theorem Core.width (h : Core p V E m s) : Repair.width s = bitsOf p := congrArg bitsOf h.law

theorem Core.scene (h : Core p V E m s) (hp : Rules p g d) (hV : V.Nonempty)
    (hs : 2*volume m V < 2^logOf p) : SceneOK s V E m g d := by
  refine ⟨by rw [h.law]; exact hp,by rw [h.width]; exact h.table,volume_pos h.positive Subset.rfl hV,
    by rw [h.law]; exact hs,h.graph.toLayout,?_,h.width.trans h.index.symm,?_,?_,
    h.positive,h.graph.degrees h.rows,h.rows,by rw [h.width]; exact h.measure,h.slots⟩
  · rw [erase,h.setup]
  · rw [height,h.setup,h.law]
  · rw [capacity,h.setup,h.law]

theorem Core.ext (h : Core p V E m s) (hm : ∀ v ∈ V, m' v = m v) : Core p V E m' s :=
  ⟨h.law,h.table.ext hm,h.graph,h.setup,fun _ hv => by rw [hm _ hv]; exact h.positive _ hv,
    fun _ hv => by rw [hm _ hv]; exact h.rows _ hv,
    fun _ hv => (h.measure _ hv).trans (hm _ hv).symm,
    fun _ hv => (h.slots _ hv).trans (hm _ hv).symm⟩
theorem Valid.ext (h : Valid p d V E m x) (hm : ∀ v ∈ V, m' v = m v) : Valid p d V E m' x :=
  ⟨h.1.ext hm,h.2.ext hm⟩

theorem valid_init (hp : Rules p g d) (m : Mass) : Valid p d ∅ ∅ m (init d p) ∧
    balance p g d (init d p) = 0 := by
  have hc := hp.cap
  have hr := hp.ratio
  have h : Rep (bitsOf p) Tally.zero ∅ m :=
    (rep_zero (by simp [Fit])).ext (by simp)
  obtain ⟨he,hb⟩ := Repair.init hp h ∅
  refine ⟨⟨⟨rfl,h,start_ok (by omega),rfl,by simp,by simp,by simp,by simp⟩,he⟩,?_⟩
  simp only [Tally.zero,mul_zero] at hb
  exact (congrArg (bank p g d * ·) (Nat.eq_zero_of_le_zero hb)).trans (mul_zero _)

theorem lookup_put {A : Type} (t : T A) (a b : A) {n u : ℕ} (hv : v < 2^n) (hu : u < 2^n) :
    lookup n (put n t (v,a)) u b = if u=v then a else lookup n t u b := by
  rw [lookup,put,get_set _ _ _ hv hu]; split <;> simp_all [lookup]

theorem Core.write (h : Core p V E m s) (hv : v < 2^bitsOf p) (i b : ℕ)
    (l : List ℕ) (hl : l.length = b) {u : ℕ} (hu : u ∈ insert v V) :
    let t := Panel.write s v i b l
    let z := if u = v then b else m u
    lookup (bitsOf p) (Repair.weight t) u 1 = z ∧ free (Repair.graph t) (reserve t) u = z := by
  have hf : u < 2^bitsOf p := (mem_insert.mp hu).elim (fun he => he ▸ hv) (h.table.fit _)
  change lookup _ (put (Repair.width s) (Repair.weight s) (v,b)) u 1 = _ ∧
    (lookup (bits (Repair.graph s)) (put (Repair.width s) (reserve s) (v,l)) u []).length = _
  rw [h.width,h.index,lookup_put _ _ _ hv hf,lookup_put _ _ _ hv hf]
  by_cases he : u=v
  · simp [he,hl]
  · have hx := (mem_insert.mp hu).resolve_left he
    have hs := h.slots _ hx
    rw [free,Route.slots,h.index] at hs
    simp [he,h.measure _ hx,hs]

end WM.Route.Panel
