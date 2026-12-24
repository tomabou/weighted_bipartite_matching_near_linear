import WeightedMatching.Tower.Tree
namespace WM.Tower
open Layer Route.Refine Finset Machine Machine.Code
noncomputable section
variable {G : Model} {H : SetE} {N h v : ℕ} {e : Arc} {rs : Profile} {x : State}
  {vs : List ℕ} {l : List Arc}

structure Data (G : Model) (N h : ℕ) (vs : List ℕ) (l : List Arc) : Prop where
  cover : G.X.card+G.E.card ≤ N
  nonempty : G.X.Nonempty
  vertices : Route.Tally.Fit G.a.n G.X
  distinct : vs.Nodup
  points : vs.toFinset=G.X
  unique : l.Nodup
  edges : l.toFinset=G.E
  plan : Plan N G h
  start : small G N G.E id 0

theorem init_spec (a : Data G N h vs l) :
    let input := (params G,vs,l)
    let y := init G.a.g G.a.d h input
    ∃ rs v, Valid G N h G.E y.1 rs v ∧ Changes G.X G.a.n (zeroes h) y.2 rs ∧
      (P.init G.a.g G.a.d h).time input+v ≤ prepare G N h := by
  have ht := current_build (Model.address (G:=G) a.vertices) a.unique a.edges
  obtain ⟨hf,hl⟩ := leaf_trace a.vertices a.nonempty a.distinct a.points
  have hv : Listing G vs (first vs) :=
    ⟨a.nonempty,hf,a.distinct,a.points,fun _ hm => a.vertices _ (a.points ▸ List.mem_toFinset.mpr hm)⟩
  obtain ⟨rs,k,hy,ho,hk⟩ := begin_spec a.plan ht hv a.start hl
  have he : l.length=G.E.card :=
    (List.toFinset_card_of_nodup a.unique).symm.trans (congrArg card a.edges)
  refine ⟨rs,k,?_,?_,?_⟩
  · simp only [init,he]; exact ⟨ht,0,hy,a.start⟩
  · simp only [init,he]; exact ho
  · have ha := P.init_time G h vs l
    rw [he,hv.length] at ha
    have := Nat.mul_le_mul_left (1400*(G.a.n+1)) (Nat.add_le_add_right a.cover 1)
    unfold prepare; ring_nf at ha this ⊢; omega

theorem Valid.erase (a : Valid G N h H x rs v) (he : e ∈ H) :
    let input := (params G,x,e)
    let y := remove G.a.g G.a.d h input
    ∃ ps w, Valid G N h (H.erase e) y.1 ps w ∧ Changes G.X G.a.n rs y.2 ps ∧
      (P.remove G.a.g G.a.d h).time input+w ≤ v+charge G h := by
  obtain ⟨ht,d,ha,hi⟩ := a
  have hh := ht.hide he
  have hi' : small G N (H.erase e) id (d+lost G.copies id e) := by
    unfold small used
    rw [add_comm d,← add_assoc,delete_mass _ he]; exact hi
  obtain ⟨ps,w,hp,ho,hk⟩ := delete_spec ha he ht.sub hh hi' (.refl ..)
  refine ⟨ps,w,⟨hh,_,hp,hi'⟩,ho,?_⟩
  have := P.remove_time G h x e; unfold charge; omega
end
end WM.Tower
