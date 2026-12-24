import WeightedMatching.Cut.Residual

namespace WM.Route.Cut
open Machine Trie Finset
noncomputable section

variable {x : Settings} {V U : Verts} {E F : Edges} {l : Source} {t : Slots} {s : State}
  {D A b R j k v B : ℕ} {m : Mass} {d : Rank} {y : List Shipment}

theorem unweighted_cut (g : Layout x V E) (h : Ok x V E l t s) (hm : erase x)
    (hc : Closed U F) (he : F ⊆ E) (hn : ∀ e ∈ F, e ∉ channels (sent s))
    (hr : Range U F unit D b k R) (hR : R+R ≤ height x)
    (ha : (layer U (high x s) 0).Nonempty) (hb : (layer U (low x s) 0).Nonempty) :
    Candidate U F unit b R (choose U unit R (high x s) (low x s)) := by
  have hh := erased g h hm hc he hn
  refine ⟨choose_light (opposite x s hR U) unit,?_⟩
  have hf : ∀ d : Rank, Profile U F d 1 (fun _ => 0) → (layer U d 0).Nonempty →
      ∃ j < R, b*cut F (layer U d j) < volume unit (layer U d j) := by
    intro d hd hd'
    exact hd.sparse hr.degrees hr.positive hr.ratio hr.bound
      (layer_pos unit (by simp [unit]) hd') hr.radius (by intros; simp [flowOut])
  unfold choose; split
  · exact hf _ hh.1 ha
  · exact hf _ hh.2 hb

end
end WM.Route.Cut
