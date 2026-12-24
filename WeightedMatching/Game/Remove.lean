import WeightedMatching.Game.Ground

namespace WM.Route.Game
open Finset Trie Cut

def lighter (n : ℕ) (w a : List ℕ) :=
  if decide (2*a.length ≤ w.length) then a else difference n w a

structure Light (v : List ℕ) (E : Edges) (z : ℕ) (d : List ℕ) : Prop where
  nodup : d.Nodup
  sub : d.toFinset ⊆ v.toFinset
  small : 2*d.length ≤ v.length
  large : z < 2*d.length
  sparse : 100*cut E d.toFinset ≤ d.length

variable {x : Env} {w u v d : List ℕ} {i j z n : ℕ} {g : Links} {E : Edges}

theorem light (hv : v.Nodup) (hf : Fits n v) (hc : Closed v.toFinset E)
    (h : Greedy.Large v.toFinset E 100 z d) : Light v E z (lighter n v d) := by
  have ha := card_sdiff_add_card_eq_card h.sub
  rw [List.toFinset_card_of_nodup h.nodup,List.toFinset_card_of_nodup hv] at ha
  have hb := h.size
  have hs := h.sparse
  unfold Greedy.small at hb hs
  simp only [lighter,decide_eq_true_eq]
  split
  · next he => exact ⟨h.nodup,h.sub,he,by omega,by omega⟩
  · next he =>
    have hd : Fits n d := fun _ hm => hf _ (List.mem_toFinset.mp (h.sub (List.mem_toFinset.mpr hm)))
    have hl : (difference n v d).toFinset = _ := omit_eq hf hd
    have hn : (difference n v d).Nodup := hv.filter _
    have hm : (difference n v d).length = (v.toFinset \ d.toFinset).card := by
      rw [← hl,List.toFinset_card_of_nodup hn]
    exact ⟨hn,hl ▸ sdiff_subset,by omega,by omega,by rw [hl,cut_compl hc]; omega⟩

theorem Removed.more (h : Removed x w g j u) (hw : InputOK x w g)
    (hf : 4*u.length < w.length)
    (hd : Light (nodes (place x w g u)) (net (place x w g u)) (tolerance x w) d) :
    Removed x w g (j+1) (u++d) := by
  have hh := hd.sub
  rw [h.eq hw] at hh
  have ht := hd.small
  have hl := h.left hw
  refine ⟨by rw [List.toFinset_append]; exact union_subset h.sub (hh.trans sdiff_subset),
    List.nodup_append.mpr ⟨h.nodup,hd.nodup,?_⟩,by rw [List.length_append]; omega,?_,?_⟩
  · intro v hv y hy he; subst v
    exact (mem_sdiff.mp (hh (List.mem_toFinset.mpr hy))).2 (List.mem_toFinset.mpr hv)
  · have hc := cut_add (V := w.toFinset) (E := graph g) hw.graph.closed u.toFinset d.toFinset
    rw [graph_cost,graph_cost,cut_induced] at hc
    have hs := hd.sparse
    rw [h.net_eq hw,graph_cost] at hs
    rw [List.toFinset_append,List.length_append]
    have := h.sparse; omega
  · intro _
    have hp := h.progress hf
    have hy := hw.low.trans_le (Nat.mul_le_mul_left _ hd.large)
    rw [List.length_append]
    ring_nf at *; omega

theorem Removed.take (h : Removed x w g j u) (hw : InputOK x w g)
    (hf : 4*u.length < w.length) (hd : Separated (place x w g u) d) :
    Removed x w g (j+1) (u++lighter (bits x) (nodes (place x w g u)) d) := by
  have hc := h.common hw
  obtain ⟨_,hh⟩ := hc.ok
  exact h.more hw hf (light hc.nodup hc.fit hh.graph.closed hd)

theorem Removed.result (h : Removed x w g j u) (hw : InputOK x w g) (he : attempts x ≤ j) :
    Ordinary w.toFinset g (lighter (bits x) w u) := by
  have ht : w.length ≤ 4*u.length := by
    by_contra! hu
    have hh := (Nat.mul_le_mul_right w.length he).trans (h.progress hu)
    rw [mul_comm 2,mul_assoc] at hh
    have := Nat.le_of_mul_le_mul_left hh (show 0 < attempts x by have := hw.high; omega)
    omega
  have hs := h.size
  have hp := h.sparse
  have hw' := hw.site
  simp only [lighter,decide_eq_true_eq]
  split
  · next hf =>
    exact ⟨⟨h.nodup,h.sub,by rw [hw'.card]; exact hf⟩,by rw [hw'.card]; exact ht,
      by rw [hw'.card]; omega⟩
  · next hf =>
    have hl : (difference (bits x) w u).length + u.length = w.length := h.left hw
    have hm : (difference (bits x) w u).toFinset = w.toFinset \ u.toFinset := h.eq hw
    obtain ⟨_,_,hh⟩ := hw.history
    exact ⟨⟨hw'.nodup.filter _,hm ▸ sdiff_subset,by rw [hw'.card]; omega⟩,
      by rw [hw'.card]; omega,by rw [hm,cost_compl hh.inside,hw'.card]; omega⟩

end WM.Route.Game
