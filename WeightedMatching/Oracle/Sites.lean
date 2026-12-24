import WeightedMatching.Oracle.Programs
namespace WM.Oracle
open Scale Finset Machine Machine.Code
open Layer (Arc SetE L R)
open Atlas (net)
noncomputable section
abbrev Arcs := List Arc
def points (l : Arcs) := 0::l.flatMap (fun e => [L e,R e])
def sites (n : ℕ) (l : Arcs) := Trie.unique n id (points l)
structure Lists (E : SetE) (l : Arcs) : Prop where
  unique : l.Nodup
  exact : l.toFinset=E
structure Scope (n : ℕ) (E : SetE) (vs : List ℕ) : Prop where
  unique : vs.Nodup
  fits : Trie.Fits n vs
  nonempty : vs.toFinset.Nonempty
  cover : Expansion.Closed (net E) vs.toFinset
  bound : vs.length≤2*E.card+1

variable {l : Arcs} {E : SetE} {n k v : ℕ} {vs : List ℕ} {e : Arc}

theorem Lists.mem (h : Lists E l) : e ∈ l ↔ e ∈ E := by rw [← h.exact,List.mem_toFinset]
theorem Lists.length (h : Lists E l) : l.length=E.card :=
  (List.toFinset_card_of_nodup h.unique).symm.trans (congrArg card h.exact)
theorem points_length (l : Arcs) : (points l).length=2*l.length+1 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [points,List.length_cons,List.flatMap_cons,List.cons_append,List.nil_append] at *; omega
theorem scope (h : Atlas.Regular n k E) (hl : Lists E l) : Scope n E (sites n l) := by
  have hf : Trie.Bounded n id (points l) := by
    intro u hu
    simp only [points,List.mem_cons,List.mem_flatMap,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|⟨e,he,rfl|rfl⟩
    · exact Atlas.base_pos _
    · exact (h.data _ (hl.mem.mp he)).left
    · exact (h.data _ (hl.mem.mp he)).right
  have hm (v : ℕ) : v ∈ sites n l ↔ v ∈ points l := Trie.mem_unique hf (fun _ _ _ _ h => h) v
  refine ⟨Trie.nodup hf,fun _ h => hf _ ((hm _).mp h),
    ⟨0,List.mem_toFinset.mpr ((hm _).mpr List.mem_cons_self)⟩,?_,?_⟩
  · intro e he
    have hl' := hl.mem.mpr he
    exact ⟨List.mem_toFinset.mpr ((hm _).mpr (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨e,hl',List.mem_cons_self⟩))),List.mem_toFinset.mpr ((hm _).mpr
      (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e,hl',List.mem_cons_of_mem _ List.mem_cons_self⟩)))⟩
  · exact (Trie.unique_sub hf).length_le.trans_eq (by rw [points_length,hl.length])

theorem Scope.fit (h : Scope n E vs) : Route.Tally.Fit n vs.toFinset :=
  fun _ hm => h.fits _ (List.mem_toFinset.mp hm)

namespace P
def ends : Code ℝ (fun e : Arc => [L e,R e]) :=
  arg.fst.snd.fst.binary (arg.fst.snd.snd.fst.binary (atom .nil) .cons) .cons
def points : Code ℝ Oracle.points :=
  (atom .zeroI).binary (arg.flatMap (arg.snd.seq ends)) .cons
def sites : Code ℝ (fun a : ℕ × Arcs => Oracle.sites a.1 a.2) :=
  (arg.fst.pair (arg.snd.seq points)).seq (Trie.P.unique arg)
theorem points_time (l : Arcs) : points.time l ≤ 170*l.length+15 := by
  have hh := flatMap_le (arg (W:=ℝ) (Γ:=Arcs)) (arg.snd.seq ends) l 40 2
    (fun _ _ => ⟨by unfold ends; scalar_time; omega,le_rfl⟩)
  unfold points; scalar_time; unfold arg snd at hh; rw [time_atom] at hh; simp only [WM.Machine.Op.steps] at hh; omega
theorem sites_time (n : ℕ) (l : Arcs) : sites.time (n,l) ≤ 1000*(n+1)*(l.length+1) := by
  have := points_time l
  have hh := Trie.P.unique_time (arg (Γ:=ℕ)) (c:=1) (fun _ => le_rfl) n (Oracle.points l)
  rw [points_length] at hh
  unfold sites; scalar_time; unfold arg at hh; ring_nf at *; omega

end P
end
end WM.Oracle
