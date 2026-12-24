import WeightedMatching.Tally.Time

/-! Persistent certificates at distances j from the top.
Only the paths index and the residual dictionary are run-time fields. -/
namespace WM.Route.Repair
open Cut Finset Tally

abbrev Rule := Game.Env × (ℕ × ℕ × ℕ) × ℕ × ℕ
def bitsOf (p : Rule) := Game.bits p.1
def logOf (p : Rule) := Game.lg p.1
def turns (p : Rule) := Game.rounds p.1
def ratio (p : Rule) := p.2.1.1
def radius (p : Rule) := p.2.1.2.1
def cap (p : Rule) := p.2.1.2.2
def mult (p : Rule) := p.2.2.1
def base (p : Rule) := p.2.2.2
def margin (p : Rule) := 16*mult p

def lossAt (p : Rule) (j : ℕ) := 2^j*(4*Game.rate p.1)
def degreeAt (p : Rule) : ℕ → ℕ
  | 0 => 2*turns p
  | j+1 => mult p*degreeAt p j + 1
def loadAt (p : Rule) (j : ℕ) := (turns p+j)*cap p
def limit (p : Rule) (j : ℕ) := (turns p+j)*2^logOf p
def quality (p : Rule) (d : ℕ) := lossAt p d * loadAt p d
def demandAt (p : Rule) (d : ℕ) := mult p*degreeAt p d + 2

structure Rules (p : Rule) (g d : ℕ) : Prop where
  game : Game.Tuned p.1 g
  size : 2^logOf p ≤ Game.capacity p.1 g
  space : limit p d ≤ 2^bitsOf p
  power : 2^logOf p ≤ base p^d
  positive : 1 ≤ base p
  copies : 4*lossAt p d ≤ mult p
  ratio : 0 < Repair.ratio p
  reach : 4*Repair.ratio p*logOf p ≤ radius p
  room : 2*Repair.ratio p*demandAt p d ≤ cap p

abbrev Level := Journal.Log × Bag
def count (a : Level) := a.2.1

def Good (p : Rule) (V : Verts) (E : Edges) (m γ : Mass) (j : ℕ) (a : Level) :=
  ∃ r l, Rep (bitsOf p) a.2 V r ∧ Journal.Valid (bitsOf p) E (loadAt p j) a.1 l ∧
    Certificate V E m γ (degreeAt p j) (lossAt p j) (loadAt p j) r (Journal.paths l) ∧
    a.1.1.1 ≤ limit p j

def emptyLevel (a : Bag) : Level := (Journal.empty,a)
def plus (n : ℕ) (a : Level) (v i : ℕ) : Level := (a.1,bump n a.2 v i)
def addEdge (n : ℕ) (a : Level) (e : Edge) : Level := (Journal.prep n a.1 e,a.2)
def dropEdge (n : ℕ) (a : Level) (e : Edge) : Level :=
  let h := Journal.withdraw n a.1 e
  (h.1,accumulate n a.2 h.2)
def divide (n : ℕ) (a : Level) (w : List ℕ) : Level × Level :=
  let b := Tally.partition n a.2 w
  ((a.1,b.1),a.1,b.2)
def growMass (V : Verts) (m : Mass) (v i : ℕ) := combined (trim V m) (fun u => if u=v then i else 0)

variable {p : Rule} {g d i j k : ℕ} {V U : Verts} {E F : Edges} {m γ : Mass}
  {a : Level} {b : Bag} {e : Edge} {v : ℕ} {w : List ℕ}

theorem turns_pos (p : Rule) : 1 ≤ turns p := Game.rounds_pos _
theorem loss_succ (p : Rule) (j : ℕ) : lossAt p (j+1) = 2*lossAt p j := by
  unfold lossAt; rw [pow_succ]; ring
theorem load_succ (p : Rule) (j : ℕ) : loadAt p (j+1) = loadAt p j + cap p := by
  unfold loadAt; ring
theorem limit_succ (p : Rule) (j : ℕ) : limit p (j+1) = limit p j + 2^logOf p := by
  unfold limit; ring
theorem loss_mono (p : Rule) : Monotone (lossAt p) :=
  monotone_nat_of_le_succ fun j => by rw [loss_succ]; omega
theorem load_mono (p : Rule) : Monotone (loadAt p) :=
  monotone_nat_of_le_succ fun j => by rw [load_succ]; omega
theorem limit_mono (p : Rule) : Monotone (limit p) :=
  monotone_nat_of_le_succ fun j => by rw [limit_succ]; exact Nat.le_add_right _ _
theorem degree_pos (p : Rule) (j : ℕ) : 1 ≤ degreeAt p j := by
  cases j <;> rw [degreeAt] <;> have := turns_pos p <;> omega

theorem Rules.loss_pos (h : Rules p g d) (j : ℕ) : 1 ≤ lossAt p j := by
  have hl : 0 < Game.rate p.1 := h.game.scale ▸ pow_pos h.game.positive _
  unfold lossAt; exact Nat.mul_pos (by positivity) (by omega)
theorem Rules.mult_pos (h : Rules p g d) : 1 ≤ mult p := by
  have := h.copies; have := h.loss_pos d; omega
theorem Rules.margin_pos (h : Rules p g d) : 1 ≤ margin p := by
  have := h.mult_pos; unfold margin; omega
theorem Rules.degree_mono (h : Rules p g d) : Monotone (degreeAt p) :=
  monotone_nat_of_le_succ fun j => by
    rw [degreeAt]; have := Nat.le_mul_of_pos_left (degreeAt p j) h.mult_pos; omega
theorem Rules.store (h : Rules p g d) (hj : j ≤ d) : limit p j ≤ 2^bitsOf p :=
  (limit_mono p hj).trans h.space
theorem Rules.cap (h : Rules p g d) : 2*Repair.ratio p*2 ≤ Repair.cap p :=
  (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans h.room

theorem Good.inherit (h : Good p V E m γ j a) (hp : Rules p g d) (hk : j ≤ k) :
    Good p V E m γ k a := by
  obtain ⟨r,l,hr,hj,hh,hn⟩ := h
  exact ⟨r,l,hr,hj.weaken (load_mono _ hk),
    hh.weaken (hp.degree_mono hk) (loss_mono _ hk) (load_mono _ hk),hn.trans (limit_mono _ hk)⟩

theorem beginLevel (hp : Rules p g d) (h : Rep (bitsOf p) b V m) (E : Edges) (γ : Mass) (j : ℕ) :
    Good p V E m γ j (emptyLevel b) :=
  ⟨m,[],h,Journal.valid_empty _ _ _,blank _ _ _ _ (degree_pos _ _) (hp.loss_pos _) _,Nat.zero_le _⟩

theorem Good.stable (h : Good p V E m γ j a) (hc : Closed V E) (hz : count a = 0) :
    Expands V E m (quality p j) := by
  obtain ⟨r,l,hr,_,hh,_⟩ := h
  exact hh.stable hc (hr.size.symm.trans hz)

theorem Good.ext (h : Good p V E m γ j a) {m' γ' : Mass} (hm : ∀ v ∈ V, m' v = m v)
    (hg : ∀ v ∈ V, γ' v = γ v) : Good p V E m' γ' j a := by
  obtain ⟨r,l,hr,hj,hh,hn⟩ := h
  exact ⟨r,l,hr,hj,hh.ext hm (fun _ _ => rfl) hg,hn⟩

theorem Good.plus (h : Good p V E m γ j a) (hp : Rules p g d)
    (hu : V ⊆ U) (hf : Fit (bitsOf p) U) (hv : v ∈ U) (i : ℕ) :
    Good p U E (growMass V m v i) (trim V γ) j (Repair.plus (bitsOf p) a v i) ∧
    count (Repair.plus (bitsOf p) a v i) = count a+i := by
  obtain ⟨r,l,hr,hj,hh,hn⟩ := h
  refine ⟨⟨_,l,(hr.larger hu hf).bump hv i,hj,
    hh.grow (degree_pos _ _) (hp.loss_pos _) hu Subset.rfl _,hn⟩,?_⟩
  exact (hr.toValid.bump (hf _ hv) i).2

theorem Good.add (h : Good p V E m γ j a) (hf : Journal.Fit (bitsOf p) (insert e E)) (he : e ∉ E) :
    Good p V (insert e E) m γ j (addEdge (bitsOf p) a e) := by
  obtain ⟨r,l,hr,hj,hh,hn⟩ := h
  exact ⟨r,l,hr,hj.insert hf he hh.paths,⟨hh.inside,⟨fun _ ha => Greedy.Walk_sub
    (hh.paths.walk _ ha) (subset_insert _ _),hh.paths.load⟩,hh.bound,hh.cut⟩,hn⟩

theorem Good.drop (h : Good p V E m γ j a) (hp : Rules p g d) (hi : j ≤ d) (he : e ∈ E) :
    Good p V (E.erase e) m γ j (dropEdge (bitsOf p) a e) ∧
    count (dropEdge (bitsOf p) a e) ≤ count a+2*loadAt p d := by
  obtain ⟨r,l,hr,hj,hh,hn⟩ := h
  have hf := hn.trans (hp.store hi)
  obtain ⟨hl,hb⟩ := hj.paid hf he
  have hu : Within V (Journal.withdraw (bitsOf p) a.1 e).2 :=
    fun _ ha => (hh.inside.sub (y := doomed e _) List.filter_sublist.subset) _ (hl.mem_iff.mp ha)
  refine ⟨⟨_,_,(hr.accumulate hu).ext (m' := fun v => r v+degree (doomed e (Journal.paths l)) v) ?_,
      hj.withdraw hf he,?_,hn⟩,?_⟩
  · intro v _; rw [combined,freq_perm hl]; rfl
  · rw [Journal.paths_remain]; exact hh.erase e
  · unfold count dropEdge; dsimp only
    rw [hr.accumulate_size hu]
    exact Nat.add_le_add_left (hb.trans (Nat.mul_le_mul_left _ (load_mono _ hi))) _

theorem Good.restrict (h : Good p V E m γ j a) (hs : U ⊆ V) (hu : Intact E U)
    (hb : ∀ r, Rep (bitsOf p) a.2 V r → Rep (bitsOf p) b U r) :
    Good p U (induced E U) m γ j (a.1,b) := by
  obtain ⟨r,l,hr,hj,hh,hn⟩ := h
  refine ⟨r,_,hb r hr,hj.share hu hh.paths,?_,hn⟩
  rw [Journal.paths_restrict]; exact hh.localize hs hu

theorem Good.divide (h : Good p V E m γ j a) (hn : w.Nodup) (hs : w.toFinset ⊆ V)
    (hl : Intact E (V \ w.toFinset)) (hr : Intact E w.toFinset) :
    let b := Repair.divide (bitsOf p) a w
    Good p (V \ w.toFinset) (induced E (V \ w.toFinset)) m γ j b.1 ∧
    Good p w.toFinset (induced E w.toFinset) m γ j b.2 ∧
    count b.1 + count b.2 = count a := by
  refine ⟨h.restrict sdiff_subset hl (fun _ ht => (ht.partition hn hs).1),
    h.restrict hs hr (fun _ ht => (ht.partition hn hs).2),?_⟩
  obtain ⟨r,l,ht,_⟩ := h
  obtain ⟨ha,hb⟩ := ht.partition hn hs
  exact (congrArg₂ (·+·) ha.size hb.size).trans ((volume_sub r hs).trans ht.size.symm)

end WM.Route.Repair
