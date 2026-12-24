import WeightedMatching.Desk.Refresh

/-! Only the reported original records are used to compute the update.
This also covers replacing an edge by a record of equal coefficient. -/
namespace WM.Desk
open Root Finset
open Layer (Arc SetE)
open Forest (colors)
open Batch (after reset)
noncomputable section

def color (w r : ℕ) (v : File) (e : Item) : Arc := arc r e (fetch w v (loc r e)).2.2
def select (w r : ℕ) (v : File) (l : ListE) :=
  (solution w r v l).map (color w r v)
def edits (w r : ℕ) (v v' : File) (l : ListE) : Delta.Edits :=
  (select w r v l,select w r v' l)
theorem select_le (w r : ℕ) (v : File) (l : ListE) :
    (select w r v l).length≤l.length := by
  rw [select,List.length_map]; exact List.length_filter_le ..
theorem edits_le (w r : ℕ) (v v' : File) (l : ListE) :
    Delta.cost (edits w r v v' l)≤2*l.length := by
  rw [two_mul]; exact Nat.add_le_add (select_le ..) (select_le ..)

variable {G : Graph} {w b h M L : ℕ} {t : ℝ} {S : State} {u : Cells} {s : Cable.Scene}
  {x y : Mem h} {e : Item} {H : Group} {l : ListE}

theorem Rep.select (hx : Rep G w b t S u s x) (hl : Lists H l) (hs : l ⊆ G.edges) :
    let z := select w G.r x.2 l
    z.Nodup ∧ z.toFinset ⊆ Root.image G.r S ∧
      Root.image G.r S \ z.toFinset=(S.live \ H).image (paint G.r S) := by
  let z := Desk.solution w G.r x.2 l
  have hmem (e : Item) : e ∈ z ↔ e ∈ H ∧ e ∈ S.live := by
    rw [show z=Desk.solution w G.r x.2 l from rfl,Desk.solution,List.mem_filter,hl.mem]
    refine and_congr_right (fun hm => ?_)
    have he := hs (hl.mem.mpr hm)
    by_cases hh : e ∈ S.live
    · simp [hx.present _ hh,hh]
    · simp [hx.absent _ (hx.places.fits _ he) (hx.free he hh),hh]
  have hu : z.Nodup := hl.unique.filter _
  have heq : Desk.select w G.r x.2 l=z.map (paint G.r S) := by
    apply List.map_congr_left; intro e he
    rw [color,hx.fetch ((hmem e).mp he).2]; rfl
  have hi := injective hx.places.simple hx.sub
  have hv : ∀ e ∈ z, e ∈ S.live := fun e he => ((hmem e).mp he).2
  rw [heq]
  refine ⟨hu.map_on (fun _ he _ hf => hi (hv _ he) (hv _ hf)),?_,?_⟩
  · intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact mem_image_of_mem _ (hv _ he)
  · ext a
    constructor
    · intro ha
      obtain ⟨hm,hn⟩ := mem_sdiff.mp ha
      obtain ⟨e,he,rfl⟩ := mem_image.mp hm
      have hn' : e ∉ H := fun he' => hn (List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨e,(hmem e).mpr ⟨he',he⟩,rfl⟩))
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨he,hn'⟩)
    · intro ha
      obtain ⟨e,he,rfl⟩ := mem_image.mp ha
      obtain ⟨hm,hn⟩ := mem_sdiff.mp he
      apply mem_sdiff.mpr; refine ⟨mem_image_of_mem _ hm,fun h => ?_⟩
      obtain ⟨f,hf,heq'⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact hn (hi (hv _ hf) hm heq' ▸ ((hmem f).mp hf).1)

theorem Rep.edits (hx : Rep G w b t S u s x) (hl : Lists H l) (hs : H ⊆ S.live)
    (hy : Rep G w b t (after L M (colors b h) S u H) (reset (colors b h) u H) s y) :
    Delta.Valid (Root.image G.r S) (Root.image G.r (after L M (colors b h) S u H))
      (edits w G.r x.2 y.2 l) := by
  let T := after L M (colors b h) S u H
  have hsub : l ⊆ G.edges := fun _ he => hx.inside (hs (hl.mem.mp he))
  obtain ⟨ho,h₁,h₂⟩ := hx.select hl hsub
  obtain ⟨hn,h₃,h₄⟩ := hy.select hl hsub
  refine ⟨ho,hn,h₁,h₃,h₂.trans (Eq.trans ?_ h₄.symm)⟩
  have hm : T.live \ H=S.live \ H := by
    ext e; simp [T,after,Round.refresh]; tauto
  rw [hm]
  exact image_congr fun e he => by
    simp only [paint,after,Round.refresh,if_neg (mem_sdiff.mp he).2]
end
end WM.Desk
