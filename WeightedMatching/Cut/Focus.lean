import WeightedMatching.Cut.ScanTime

/-! Local input to the cut scan. Only the incident rows of raised
vertices are inspected. The log may contain repeated entries. -/
namespace WM.Route.Cut
open Machine Trie Finset

def region (x : Settings) (s : State) := unique (bits x) id (journal s)
def listRows (x : Settings) (l : List ℕ) := l.flatMap (row x)
def extract (x : Settings) (l : List ℕ) :=
  (((listRows x l).filter (live x)).map Prod.fst)
def gather (x : Settings) (l : List ℕ) :=
  unique (bits x) Prod.fst (extract x l)

variable {x : Settings} {V : Verts} {E : Edges} {l : Source} {t : Slots} {s : State}
  {k v j b R B : ℕ} {e : Edge} {m : Mass} {w : T ℕ} {u : List ℕ}

theorem examine_journal (x : Settings) (s : State) (i : ℕ) :
    (journal (examine x s i)).length ≤ (journal s).length+1 := by
  unfold examine
  cases (left x (rows s) i).head? with
  | none => exact le_rfl
  | some d =>
    simp only [Option.elim_some]
    split <;> exact Nat.le_succ _

theorem go_journal (x : Settings) (s : State) (a : Token) :
    (journal (go x s a)).length ≤ (journal s).length+1 := by
  simp only [go]
  split
  · exact Nat.le_succ _
  · cases (slots x (room s) (active a.1 (stack s))).head? with
    | none => exact examine_journal _ _ _
    | some j => exact Nat.le_succ _

theorem journal_le (x : Settings) (k : ℕ) (s : State) :
    (journal ((iterate (step x) k s).elim id id)).length ≤ (journal s).length+k := by
  induction k generalizing s with
  | zero => exact le_rfl
  | succ k ih =>
    rw [iterate,step]
    cases (todo s).head? with
    | none => exact Nat.le_add_right _ _
    | some a =>
      apply le_trans (ih (go x s a))
      have := go_journal x s a
      omega

theorem journal_bound (x : Settings) (B : ℕ) (l : Source) (t : Slots) :
    (journal (solve (x,B,l,t))).length ≤ 10*(height x+1)*(B+l.length+1) := by
  apply le_trans (journal_le x _ (init l t))
  change 0 + fuel _ _ _ ≤ _
  rw [zero_add]
  exact fuel_le _ _ _

theorem gathered (g : Layout x V E) (hu : u.toFinset ⊆ V) :
    (gather x u).Nodup ∧ (gather x u).toFinset ⊆ E ∧
      ∀ e ∈ E, e.2.1 ∈ u.toFinset ∨ e.2.2 ∈ u.toFinset → e ∈ (gather x u).toFinset := by
  have hi : ∀ e ∈ extract x u, e ∈ E := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    obtain ⟨hh,hl⟩ := List.mem_filter.mp hd
    obtain ⟨v,hv,hv'⟩ := List.mem_flatMap.mp hh
    exact (g.incident v (hu (List.mem_toFinset.mpr hv)) d hv' hl).1
  have hb : Bounded (bits x) Prod.fst (extract x u) := fun _ he => g.edge _ (hi _ he)
  have hk : Keyed Prod.fst (extract x u) := fun _ ha _ hb => g.unique _ (hi _ ha) _ (hi _ hb)
  have hg : ∀ e, e ∈ (gather x u).toFinset ↔ e ∈ extract x u :=
    fun e => List.mem_toFinset.trans (mem_unique hb hk e)
  refine ⟨Trie.nodup hb,fun _ he => hi _ ((hg _).mp he),?_⟩
  intro e he hu'
  apply (hg _).mpr
  have hf : ∀ d : Dart, d.1 = e → tail d ∈ u.toFinset → e ∈ extract x u := by
    intro d hd ht
    obtain ⟨ha,hl⟩ := g.present d (hd.symm ▸ he)
    exact List.mem_map.mpr ⟨d,List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨_,List.mem_toFinset.mp ht,ha⟩,hl⟩,hd⟩
  exact hu'.elim (hf (e,true) rfl) (hf (e,false) rfl)

variable (g : Layout x V E) (h : Ok x V E l t s)
include g h

theorem region_ok : (region x s).Nodup ∧ (region x s).length ≤ (journal s).length ∧
    ∀ v, v ∈ (region x s).toFinset ↔ v ∈ V ∧ 0 < ht x (rows s) v := by
  have hb : Bounded (bits x) id (journal s) := fun _ hv => g.vertex _ (h.recorded _ hv).1
  refine ⟨Trie.nodup hb,(unique_sub hb).length_le,fun v => ?_⟩
  rw [List.mem_toFinset,region,mem_unique hb (by intro a _ b _ he; exact he)]
  exact ⟨h.recorded _,fun ⟨hv,hh⟩ => h.raised _ hv hh⟩

theorem region_in : (region x s).toFinset ⊆ V :=
  fun _ hv => (((region_ok g h).2.2 _).mp hv).1

theorem region_used : volume (free x t) (region x s).toFinset ≤ l.length := by
  apply le_trans _ (occupied h le_rfl)
  apply volume_mono
  intro v hv
  obtain ⟨hi,hh⟩ := ((region_ok g h).2.2 v).mp hv
  exact mem_filter.mpr ⟨hi,by unfold high; omega⟩

theorem region_length (hp : ∀ v ∈ V, 0 < free x t v) : (region x s).length ≤ l.length := by
  rw [← List.toFinset_card_of_nodup (region_ok g h).1,← volume_unit]
  exact le_trans (sum_le_sum (fun v hv => hp _ (region_in g h hv))) (region_used g h)

theorem region_rows (hd : ∀ v ∈ V, (row x v).length ≤ free x t v) :
    (listRows x (region x s)).length ≤ l.length := by
  rw [listRows,flat_length,← List.sum_toFinset _ (region_ok g h).1]
  exact le_trans (sum_le_sum (fun v hv => hd _ (region_in g h hv))) (region_used g h)

theorem region_covers (hw : ∀ v ∈ V, lookup (bits x) w v 1 = free x t v)
    (hR : R ≤ height x) (b : ℕ) :
    Scan.Covers V E (free x t) (high x s)
      ((Scan.pack x s w (region x s) (gather x (region x s)),b,R),true) := by
  obtain ⟨hn,he,hh⟩ := gathered g (region_in g h)
  have ha : layer V (high x s) R ⊆ (region x s).toFinset := by
    intro v hv
    obtain ⟨hi,hj⟩ := mem_filter.mp hv
    unfold high at hj
    exact ((region_ok g h).2.2 _).mpr ⟨hi,by omega⟩
  exact ⟨⟨g.ends,(region_ok g h).1,hn,region_in g h,he,hw⟩,fun _ _ => rfl,ha,
    fun _ hm ht => hh _ hm (ht.imp (fun hv => ha hv) (fun hv => ha hv))⟩

end WM.Route.Cut
