import WeightedMatching.Game.WideTime

namespace WM.Route.Game
open Finset Trie Cut

def attempts (x : Env) := 1000*rate x*rounds x
def tolerance (x : Env) (w : List ℕ) := w.length / attempts x

/-- The induced graph has to be computed by a membership table. -/
def keep (n : ℕ) (t : Mask) (e : Link) := member n t e.1 && member n t e.2
def inner (n : ℕ) (v : List ℕ) (g : Links) := g.filter (keep n (mask n v))

def ground (x : Env) (z : ℕ) (v : List ℕ) (g : Links) : Arena :=
  (((bits x,100,radius x),v,numbered (inner (bits x) v g)),lg x,z)
def place (x : Env) (w : List ℕ) (g : Links) (u : List ℕ) :=
  ground x (tolerance x w) (difference (bits x) w u) g

structure Setting (x : Env) : Prop where
  big : 32 ≤ width x
  height : groups x ≤ lg x
  space : rounds x * 2^lg x ≤ 2^bits x
  paid : jump x ≤ rate x

structure InputOK (x : Env) (w : List ℕ) (g : Links) : Prop where
  setting : Setting x
  site : Site (bits x) (lg x) w
  history : ∃ i < rounds x, History w.toFinset i g

structure Removed (x : Env) (w : List ℕ) (g : Links) (j : ℕ) (u : List ℕ) : Prop where
  sub : u.toFinset ⊆ w.toFinset
  nodup : u.Nodup
  size : 8*u.length ≤ 5*w.length
  sparse : 100*cost g u.toFinset ≤ u.length
  progress : 4*u.length < w.length → j*w.length ≤ 2*attempts x*u.length

variable {x : Env} {w u v : List ℕ} {i j z : ℕ} {g : Links}

theorem inner_eq {n : ℕ} (hw : Fits n w) (hv : Fits n v) (hi : Inside w.toFinset g) :
    inner n v g = restrict g v.toFinset := by
  apply List.filter_congr
  intro e he
  obtain ⟨ha,hb⟩ := hi e he
  apply Bool.eq_iff_iff.mpr
  simp only [keep,Bool.and_eq_true,member_mask hv
    (hw _ (List.mem_toFinset.mp ha)),member_mask hv (hw _ (List.mem_toFinset.mp hb)),
    decide_eq_true_eq,List.mem_toFinset]

theorem Setting.one (h : Setting x) (hk : 2 ≤ lg x) : 0 < rate x := by
  apply lt_of_lt_of_le _ h.paid
  have := rounds_pos x
  unfold jump load; positivity

theorem InputOK.sparse (h : InputOK x w g) : g.length ≤ rounds x*w.length := by
  obtain ⟨i,hi,hh⟩ := h.history
  have ht := hh.size
  rw [h.site.card] at ht
  have := Nat.mul_le_mul_right w.length hi.le
  omega

theorem InputOK.graph (h : InputOK x w g) : Greedy.Graph (bits x) w.toFinset (numbered g) := by
  obtain ⟨_,_,hh⟩ := h.history
  exact graph_correct h.site.bounded hh.inside (h.sparse.trans
    ((Nat.mul_le_mul_left _ h.site.limit.le).trans h.setting.space))

theorem InputOK.high (h : InputOK x w g) : 1000 ≤ attempts x := by
  have ht := Nat.le_mul_of_pos_right 1000 (h.setting.one h.site.log)
  exact ht.trans (Nat.le_mul_of_pos_right _ (rounds_pos x))

theorem InputOK.le (_h : InputOK x w g) : attempts x*tolerance x w ≤ w.length :=
  Nat.mul_div_le _ _

theorem InputOK.low (h : InputOK x w g) : w.length < attempts x*(tolerance x w+1) := by
  rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (by have := h.high; omega)).mp (Nat.lt_succ_self _)

theorem Removed.fit (h : Removed x w g j u) (hw : InputOK x w g) : Fits (bits x) u :=
  fun _ hu => hw.site.fit _ (List.mem_toFinset.mp (h.sub (List.mem_toFinset.mpr hu)))

theorem Removed.eq (h : Removed x w g j u) (hw : InputOK x w g) :
    (nodes (place x w g u)).toFinset = w.toFinset \ u.toFinset :=
  omit_eq hw.site.fit (h.fit hw)

theorem Removed.left (h : Removed x w g j u) (hw : InputOK x w g) :
    (nodes (place x w g u)).length + u.length = w.length := by
  have ht := card_sdiff_add_card_eq_card h.sub
  have hn : (nodes (place x w g u)).Nodup := hw.site.nodup.filter _
  rw [← h.eq hw,List.toFinset_card_of_nodup hn,List.toFinset_card_of_nodup h.nodup,hw.site.card] at ht
  exact ht

theorem Removed.allow (h : Removed x w g j u) (hw : InputOK x w g) :
    tolerance x w ≤ (nodes (place x w g u)).length := by
  have := (Nat.mul_le_mul_right (tolerance x w) hw.high).trans hw.le
  have := h.size
  have := h.left hw
  omega

theorem Removed.fits (_h : Removed x w g j u) (hw : InputOK x w g) :
    Fits (bits x) (nodes (place x w g u)) :=
  fun _ hv => hw.site.fit _ (List.mem_filter.mp hv).1

theorem Removed.net_eq (h : Removed x w g j u) (hw : InputOK x w g) :
    net (place x w g u) = graph (restrict g (w.toFinset \ u.toFinset)) := by
  change graph (inner (bits x) (nodes (place x w g u)) g) = _
  obtain ⟨_,_,hh⟩ := hw.history
  rw [inner_eq hw.site.fit (h.fits hw) hh.inside,h.eq hw]

theorem Removed.common (h : Removed x w g j u) (hw : InputOK x w g) :
    Common x (place x w g u) := by
  let v := nodes (place x w g u)
  have hf := h.fits hw
  have hn : v.Nodup := hw.site.nodup.filter _
  have hl := h.left hw
  have he := h.size
  have ht := hw.site.pos
  have hk := hw.site.limit
  have hc : congestion (place x w g u) = load x := by
    change (16*100*(radius x+radius x)+1)*lg x = _
    unfold load; ring
  refine ⟨⟨rounds x,?_⟩,hf,hn,by omega,by omega,hw.site.log,hc,hw.setting.big,hw.setting.paid⟩
  change Greedy.Ground ((bits x,100,radius x),v,numbered (inner (bits x) v g))
    (rounds x) (lg x)
  obtain ⟨i,hi,hh⟩ := hw.history
  rw [inner_eq hw.site.fit hf hh.inside]
  have hb : Game.bounded (restrict g v.toFinset) (rounds x) := fun y =>
    (hh.bounded.sub (restrict_sub _ _) y).trans hi.le
  have ha : g.length ≤ 2^bits x := hw.sparse.trans
    ((Nat.mul_le_mul_left _ hk.le).trans hw.setting.space)
  refine ⟨graph_correct (fun _ hv => hf _ (List.mem_toFinset.mp hv)) (restrict_inside _ _)
    ((restrict_sub _ _).length_le.trans ha),hn,
    ⟨hb.degrees _,rounds_pos _,by dsimp; decide,?_,le_rfl⟩⟩
  rw [volume_unit,List.toFinset_card_of_nodup hn]
  unfold v; omega

end WM.Route.Game
