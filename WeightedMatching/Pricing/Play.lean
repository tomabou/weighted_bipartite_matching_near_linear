import WeightedMatching.Pricing.Chunks

namespace WM.Pricing
open Route.Game
open Route
noncomputable section
def scale (x : Env) := 4*rate x
def slope (x : Env) := scale x+1
def depth (x : Env) := 4*(8*slope x)*rounds x*lg x
def crowd (x : Env) := (16*slope x*(depth x+depth x)+1)*lg x
def loadBound (x : Env) := rounds x*crowd x
def arena (x : Env) (w : List ℕ) (l : Arcs) : Arena :=
  (((bits x,slope x,depth x),w,numbered (links l)),lg x,0)
def matchAt (x : Env) (w : List ℕ) (l : Arcs) (d : ℕ) : Meeting :=
  ((x,arena x w l),chunks x d w)
def played (x : Env) (w : List ℕ) (l : Arcs) (g d : ℕ) :=
  (meet (strategy g) (matchAt x w l d)).elim Prod.fst (fun _ => [])
def childList (x : Env) (l : Arcs) (f : Frame) :=
  routeList Prod.fst (bits x) (costs (bits x) l) f.2.2

structure Play (x : Env) (g : ℕ) : Prop where
  tuned : Tuned x g
  space : 2^lg x ≤ capacity x g

structure Low (x : Env) (w : List ℕ) (l : Arcs) : Prop where
  site : Site (bits x) (lg x) w
  history : History w.toFinset (rounds x) (links l)
  expands : Route.Game.Expansion w.toFinset (links l) (scale x)

structure Output (x : Env) (w : List ℕ) (l : Arcs) (d : ℕ) (fs : Frames) : Prop where
  perm : (blocks fs).flatten.Perm w
  size : fs.length ≤ width x
  good : ∀ f ∈ fs, Low x f.1 (childList x l f) ∧ f.1.length ≤ quota x d
  paths : ∀ a ∈ trails fs, (Route.steps a).length ≤ depth x+depth x
  routes : Route.Routes (graph (links l)) (trails fs) (loadBound x)

variable {x : Env} {g d : ℕ} {w : List ℕ} {l : Arcs} {fs : Frames}

theorem Play.pos (h : Play x g) : 0 < scale x :=
  Nat.mul_pos (by decide) (h.tuned.setting.one h.tuned.log)

theorem Low.size (h : Low x w l) : 2*l.length = rounds x*w.length := by
  have hh := h.history.size
  rw [h.site.card,links,List.length_map] at hh
  exact hh

theorem Low.fit (h : Low x w l) (hp : Play x g) : Fits (bits x) w.toFinset l := by
  have hh := (Nat.mul_lt_mul_of_pos_left h.site.limit (rounds_pos x)).trans_le hp.tuned.space
  exact ⟨fun e he => h.history.inside (Pricing.link e) (List.mem_map_of_mem he),
    h.site.bounded,by have := h.size; omega⟩

theorem Low.field (h : Low x w l) (hp : Play x g) : FieldOK (arena x w l) := by
  refine ⟨rounds x,graph_correct h.site.bounded h.history.inside ?_,h.site.nodup,
    h.history.bounded.degrees _,rounds_pos _,?_,?_,le_rfl⟩
  · rw [links,List.length_map]; exact (h.fit hp).length.le
  · change 0 < 8*slope x; unfold slope; positivity
  · rw [Cut.volume_unit]; exact h.site.small

theorem Low.impossible (h : Low x w l) {u : List ℕ} (hs : Separated (arena x w l) u) : False := by
  have he := h.expands u.toFinset
  have hz := hs.size
  have hb := hs.sparse
  have hu : u.toFinset ⊆ w.toFinset := hs.sub
  rw [side,count,Finset.inter_eq_right.mpr hu,List.toFinset_card_of_nodup hs.nodup] at he
  change (scale x+1)*Cut.cut (graph (links l)) u.toFinset ≤ Greedy.small w.toFinset u at hb
  change 0 < 2*Greedy.small w.toFinset u at hz
  rw [graph_cost,Nat.succ_mul] at hb
  unfold Greedy.small at *
  have h0 : cost (links l) u.toFinset ≠ 0 := fun hj => by rw [hj,mul_zero] at he; omega
  omega

theorem Low.finished (h : Low x w l) (hp : Play x g) (hs : w.length ≤ quota x (d+1)) :
    Output x w l d (played x w l g d) ∧
    (Route.Game.P.meet (Route.Game.P.strategy g)).time (matchAt x w l d) ≤
      meetCost (matchAt x w l d) (complexity g x) := by
  obtain ⟨ha,hb,hc,_⟩ := P.chunks_spec h.site hs
  have hg : Grouped (verts (arena x w l)) (chunks x d w) :=
    ⟨ha.nodup_iff.mpr h.site.nodup,fun _ hv => List.mem_toFinset.mpr (ha.mem_iff.mp (List.mem_toFinset.mp hv))⟩
  have hh : PartnersOK x (capacity x g) (chunks x d w) :=
    fun u hu => ⟨(hc _ hu).1,(hc _ hu).1.limit.le.trans hp.space⟩
  obtain ⟨ht,htm⟩ := Route.Game.P.meet_spec (h.field hp) hg (core hp.tuned) hh
  refine ⟨?_,htm⟩
  change Ongoing (matchAt x w l d) _ _ (meet (strategy g) (matchAt x w l d)) at ht
  unfold played
  cases he : meet (strategy g) (matchAt x w l d) with
  | inr u => rw [he] at ht; exact (h.impossible ht).elim
  | inl t =>
    rw [he] at ht
    change Batch (arena x w l) x (capacity x g) (rounds x) (chunks x d w) t.1 t.2 at ht
    rw [← ht.same] at ha hb hc
    rw [blocks,List.length_map] at hb
    refine ⟨ha,hb,?_,fun a hu => (ht.paths _ hu).2,
      ⟨fun a hu => (ht.paths _ hu).1,ht.load⟩⟩
    intro f hf
    obtain ⟨⟨hu,hv⟩,_,hk⟩ := ht.ready _ hf
    refine ⟨⟨hu,?_,?_⟩,(hc f.1 (List.mem_map_of_mem hf)).2⟩
    · rw [childList,route_links,← hk rfl]; exact hv.history
    · rw [childList,route_links,← hk rfl]; exact hv.finished hp.tuned.log le_rfl

theorem Output.cost (h : Output x w l d fs) (hf : Fits (bits x) w.toFinset l)
    (y : Scale.Vec ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (fs.map fun f => score (childList x l f) t y).sum ≤ (loadBound x:ℝ)*score l t y := by
  have hh := route_score h.routes (bits x) (costs (bits x) l) ht y
  rw [residual_eq hf.length.le,score,Protect.error,routeList,trails,List.map_map,sum_flatMap] at hh
  unfold childList score Protect.error routeList
  simp only [List.map_map]
  exact hh

theorem Output.frame_length (h : Output x w l d fs) (f : Frame) (hf : f ∈ fs) :
    f.2.2.length ≤ rounds x*f.1.length := by
  have hh := (h.good _ hf).1.size
  rw [childList,route_length] at hh; omega

theorem Output.mass (h : Output x w l d fs) (f : Frame) (hf : f ∈ fs) :
    Route.mass f.2.2 ≤ (depth x+depth x)*(rounds x*f.1.length) := by
  have hm : Route.mass f.2.2 ≤ (f.2.2.map fun _ => depth x+depth x).sum :=
    List.sum_le_sum fun a ha => h.paths _ (List.mem_flatMap.mpr ⟨f,hf,ha⟩)
  simp only [List.map_const',List.sum_replicate,smul_eq_mul] at hm
  rw [mul_comm] at hm
  exact hm.trans (Nat.mul_le_mul_left _ (h.frame_length f hf))

end
end WM.Pricing
