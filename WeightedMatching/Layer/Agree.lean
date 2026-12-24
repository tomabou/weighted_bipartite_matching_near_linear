import WeightedMatching.Layer.Spend

namespace WM.Layer
open Route.Refine Route.Cut Finset
noncomputable section

def stamp (G : Model) (s : Owners) (w : ℕ) :=
  (G.cost+300)*w+100*(names G.X s).card

variable {G : Model} {H U : SetE} {r q s t : Owners} {b : Notice} {e : Arc}
  {N k d f w : ℕ} {x : State} {y : Step}

theorem same_count {X : Route.Verts} (h : ∀ v ∈ X, q v=r v) : count X q=count X r :=
  funext fun i => congrArg card (same_fiber h i)
theorem same_depth {X : Route.Verts} (h : ∀ v ∈ X, q v=r v) (v : ℕ) (hv : v ∈ X) :
    depth X q v=depth X r v := by rw [depth,h v hv,same_count h]; rfl
theorem same_energy (h : ∀ v ∈ G.X, q v=r v) (hs : U ⊆ G.E) : energy G q U=energy G r U := by
  refine sum_congr rfl fun e he => ?_
  obtain ⟨hl,hr⟩ := G.ends _ (hs he)
  rw [level,level,same_depth h _ hl,same_depth h _ hr]
theorem same_lock (h : ∀ v ∈ G.X, q v=r v) (hs : H ⊆ G.E) (s : Owners) :
    lock G H q (s ∘ q)=lock G H r (s ∘ r) := by
  have hv : reserve G.X q G.weight=reserve G.X r G.weight :=
    sum_congr rfl fun v hv => by rw [same_depth h v hv]
  rw [lock,lock,hv,active_eq (B:=G.toBase) hs h,
    active_eq (B:=G.toBase) hs (show ∀ v ∈ G.X, (s ∘ q) v=(s ∘ r) v from fun _ hv => congrArg s (h _ hv)),
    same_energy h ((active_sub ..).trans hs),same_energy h ((active_sub ..).trans hs)]
theorem same_units (h : ∀ v ∈ G.X, q v=r v) (hs : H ⊆ G.E) :
    (G.world q H).J=(G.world r H).J := by
  have he := active_eq (B:=G.toBase) hs h
  simp only [Model.world,he,Model.units]
  refine biUnion_congr rfl fun e he => ?_
  obtain ⟨hl,hr⟩ := G.ends _ (hs (active_sub _ _ he))
  rw [show G.unit q e=G.unit r e by funext j; simp [Model.unit,h _ hl,h _ hr]]

theorem Rep.agree (a : Rep G H r s x) (hs : H ⊆ G.E) (h : ∀ v ∈ G.X, q v=r v) : Rep G H q s x := by
  have hv : (G.world q H).V=(G.world r H).V := same_names h
  have ha : (G.world q H).A=(G.world r H).A := same_count h
  have hp : (G.world q H).pad=(G.world r H).pad :=
    funext fun v => by simp [Model.world,Model.pad,same_fiber h v]
  refine ⟨fun v hv => (a.labels v hv).trans (h v hv).symm,?_,?_,by rw [same_names h]; exact a.support⟩
  · intro i hi; rw [same_names h] at hi; rw [same_fiber h]; exact a.fibers _ hi
  · refine ⟨by rw [hv]; exact a.board.labels,by rw [hv]; exact a.board.names,a.board.ids,?_⟩
    intro i hi
    obtain ⟨m,⟨hr,ht,hg⟩,he⟩ := a.board.rows i hi
    simp only [Route.Block.World.partOf] at *
    refine ⟨m,⟨?_,?_,?_⟩,?_⟩
    · rw [hv,same_units h hs]; exact hr
    · rw [hv,ha]; exact ht
    · rw [hv,Route.Block.Protected,hp,same_units h hs]; exact hg
    · rw [hv,same_units h hs]; exact he

theorem Account.agree (a : Account G N H r s d f w x) (h : ∀ v ∈ G.X, q v=r v) :
    Account G N H q s d f w x := by
  have he : used G H q d=used G H r d := by rw [used,used,active_eq (B:=G.toBase) a.sub h]
  have hh : used G H (s ∘ q) f=used G H (s ∘ r) f := by
    rw [used,used,active_eq (B:=G.toBase) a.sub (show ∀ v ∈ G.X, (s ∘ q) v=(s ∘ r) v from
      fun _ hv => congrArg s (h _ hv))]
  exact ⟨a.rep.agree a.sub h,a.sub,by rw [small,he]; exact a.input,
    by rw [same_lock h a.sub,he,hh]; exact a.saved,
    by rw [hh]; exact a.volume,by rw [hh]; exact a.splits⟩
end
end WM.Layer
