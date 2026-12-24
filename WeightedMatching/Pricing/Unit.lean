import WeightedMatching.Pricing.Contract
namespace WM.Pricing
open Machine Machine.Code Trie Route
open Route.Game (graph numbered)
open Route.Shard (Piece Pile points verts)
open Route.Repair (logOf ratio)
noncomputable section

def used (n : ℕ) (l : Arcs) := unique n id (Game.ends (links l))
def field (l : Arcs) := graph (links l)
def ground (c : Config) (l : Arcs) : Shard.Query :=
  (factor c,rule c,used (widthH c) l,numbered (links l))
def pile (g d : ℕ) (c : Config) (l : Arcs) := Shard.assemble g d (ground c l)
def info (g : ℕ) (c : Config) (l : Arcs) (u : Pile) :=
  gather (widthH c) u points (partPrice g c (costs (widthH c) l))
def packet (g d : ℕ) (c : Config) (l : Arcs) := info g c l (pile g d c l)
def next (g d : ℕ) (c : Config) (l : Arcs) := contract (widthH c) (packet g d c l) l

structure Input (c : Config) (l : Arcs) : Prop where
  bounded : ∀ e ∈ l, src e < 2^widthH c ∧ dst e < 2^widthH c
  length : l.length < 2^widthH c
  volume : 8*l.length < 2^logOf (rule c)

structure Session (c : Config) (g d : ℕ) (l : Arcs) (u : Pile) : Prop where
  tuned : Tuned c g d
  input : Input c l
  parts : Shard.Decomposed (rule c) d (factor c) (used (widthH c) l) (numbered (links l)) u

variable {c : Config} {g d n : ℕ} {l : Arcs} {u : Pile}
theorem ends_length (l : Arcs) : (Game.ends (links l)).length = 2*l.length := by
  simp [Game.ends,links,two_mul]

namespace Input
variable (h : Input c l)
include h
theorem ends : Bounded (widthH c) id (Game.ends (links l)) := by
  intro v hv
  rcases List.mem_append.mp hv with ha|ha
  · obtain ⟨_,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e,hmem,rfl⟩ := List.mem_map.mp he
    exact (h.bounded e hmem).1
  · obtain ⟨_,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e,hmem,rfl⟩ := List.mem_map.mp he
    exact (h.bounded e hmem).2
theorem small : (used (widthH c) l).length ≤ 2*l.length :=
  (unique_sub h.ends).length_le.trans (ends_length _).le
theorem nodup : (used (widthH c) l).Nodup := Trie.nodup h.ends
theorem fit : Trie.Fits (widthH c) (used (widthH c) l) :=
  fun _ hv => h.ends _ ((unique_sub h.ends).subset hv)
theorem inside : Game.Inside (used (widthH c) l).toFinset (links l) := by
  intro a ha
  have hh (v : ℕ) (hv : v ∈ Game.ends (links l)) : v ∈ (used (widthH c) l).toFinset :=
    List.mem_toFinset.mpr ((mem_unique h.ends (fun _ _ _ _ he => he) _).mpr hv)
  exact ⟨hh _ (List.mem_append_left _ (List.mem_map_of_mem ha)),
    hh _ (List.mem_append_right _ (List.mem_map_of_mem ha))⟩
theorem fits : Fits (widthH c) (used (widthH c) l).toFinset l :=
  ⟨fun e he => h.inside (link e) (List.mem_map_of_mem he),
    fun _ hv => h.fit _ (List.mem_toFinset.mp hv),h.length⟩
theorem data : Shard.Data (rule c) (used (widthH c) l) (numbered (links l)) := by
  have hg := Game.graph_correct h.fits.bounded h.inside (by rw [links,List.length_map]; exact h.length.le)
  refine ⟨h.nodup,hg.nodup,hg.bounded,
    ⟨fun _ he => hg.fit _ (List.mem_toFinset.mp he),
    fun _ he _ hf => hg.keyed _ (List.mem_toFinset.mp he) _ (List.mem_toFinset.mp hf)⟩,
    hg.closed,?_⟩
  rw [Shard.initialVol,List.toFinset_card_of_nodup h.nodup,List.toFinset_card_of_nodup hg.nodup,
    Game.length_numbered,links,List.length_map]
  have := h.small
  have := h.volume
  omega
theorem session (hc : Tuned c g d) : Session c g d l (pile g d c l) :=
  ⟨hc,h,(Shard.assemble_spec hc.params h.data).1⟩
end Input

namespace Session
variable (h : Session c g d l u)
include h
theorem stable {a : Piece} (ha : a ∈ u) : Shard.Stable (rule c) d (factor c) (field l) a :=
  h.parts.blocks _ ha
theorem cover : Cover (widthH c) (used (widthH c) l) u points := by
  refine ⟨h.input.fit,h.input.nodup,h.parts.perm,?_⟩
  intro a ha
  obtain ⟨V,m,hr,_⟩ := h.stable ha
  exact List.length_pos_iff.mp (hr.length.symm ▸ Finset.card_pos.mpr hr.ne)
theorem closed : Cut.Closed (used (widthH c) l).toFinset (field l) := h.input.data.closed
theorem edges : (internal (field l) (tag (widthH c) (info g c l u))).card =
    Shard.total (Shard.kept (field l)) u := h.cover.edge_count h.closed _
theorem drop :
    ratio (rule c)*(contract (widthH c) (info g c l u) l).length ≤ 8*logOf (rule c)*l.length := by
  obtain ⟨k,hk,hb⟩ := h.parts.cross
  rw [Game.length_numbered,links,List.length_map] at hk hb
  have hh := split_count (field l) (tag (widthH c) (info g c l u))
  have he : (field l).card = l.length := by
    rw [field,graph,List.toFinset_card_of_nodup (Game.nodup _),Game.length_numbered,links,List.length_map]
  rw [h.edges,he] at hh
  change Shard.total (Shard.kept (field l)) u+k = l.length at hk
  rw [contract_size h.input.length.le,show outside (graph (links l)) _ = outside (field l)
      (tag (widthH c) (info g c l u)) from rfl,show (outside (field l)
      (tag (widthH c) (info g c l u))).card = k by omega]
  apply hb.trans
  have := Nat.mul_le_mul_left (logOf (rule c)) h.input.small
  ring_nf at *; omega
theorem following : Input c (contract (widthH c) (info g c l u) l) := by
  have hs := contract_le (widthH c) (info g c l u) l
  refine ⟨?_,hs.trans_lt h.input.length,(Nat.mul_le_mul_left _ hs).trans_lt h.input.volume⟩
  intro e he
  have hf := h.input.fits.shrink (h.cover.toName (partPrice g c (costs (widthH c) l)))
    (fun _ hi => h.cover.indices _ (List.mem_toFinset.mp hi)) (quoteAt (widthH c) (info g c l u))
  obtain ⟨ha,hb⟩ := hf.inside e (List.mem_filter.mp he).1
  exact ⟨hf.bounded _ ha,hf.bounded _ hb⟩
end Session
end
end WM.Pricing
