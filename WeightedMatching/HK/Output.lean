import WeightedMatching.HK.Init

/-! Extract the original numbered records, keeping parallel input edges
distinct. -/
namespace WM.HK

variable {W : Type}

def picked (s : RAM W) (e : Edge W) : Bool :=
  (s.2 (dst e)).elim false (fun a => decide (number a = number e))

def collect (E : Edges W) (s : RAM W) : Edges W :=
  E.foldl (fun acc e => if picked s e then e::acc else acc) []

variable {M : Edges W} {s : RAM W} {G : Instance W}

theorem collect_eq (E : Edges W) (s : RAM W) :
    collect E s = (E.filter (picked s)).reverse := by
  rw [collect,← List.foldl_filter (p := picked s) (f := fun a e => e::a),Machine.Code.foldCons]

theorem Stored.picked_iff (h : Stored G s M) {e : Edge W} (he : e ∈ G.edges) :
    picked s e = true ↔ e ∈ M := by
  constructor
  · intro hp
    cases ha : s.2 (dst e) with
    | none => simp [picked,ha] at hp
    | some a =>
      simp [picked,ha] at hp
      have hm := ((h.atRight _ (G.bounds e he).2 _).mp ha).1
      exact (List.inj_on_of_nodup_map G.numbered (h.valid.sub hm) he hp) ▸ hm
  · intro hm
    simp [picked,h.get hm]

theorem Stored.perm (h : Stored G s M) : (collect G.edges s).Perm M := by
  rw [collect_eq]
  apply (List.perm_ext_iff_of_nodup (List.nodup_reverse.mpr (G.nodup.filter (picked s))) h.valid.nodup).mpr
  intro e
  rw [List.mem_reverse,List.mem_filter]
  exact ⟨fun hh => (h.picked_iff hh.1).mp hh.2,fun hm =>
    ⟨h.valid.sub hm,(h.picked_iff (h.valid.sub hm)).mpr hm⟩⟩

theorem Stored.extract (h : Stored G s M) (hb : G.l = G.r) (hf : Free G M []) :
    Perfect G (collect G.edges s) := by
  have hp := h.perm
  have hm : Matching G.edges (collect G.edges s) :=
    ⟨fun _ he => h.valid.sub (hp.mem_iff.mp he),
      h.valid.left.perm (hp.symm.map _),h.valid.right.perm (hp.symm.map _)⟩
  have hl : M.length = G.l := hf.count
  exact hm.perfect_iff.mpr ⟨hp.length_eq.trans hl,hp.length_eq.trans (hl.trans hb)⟩

end WM.HK
