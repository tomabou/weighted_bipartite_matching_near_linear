import WeightedMatching.Layer.Select
namespace WM.Layer
open Finset Route.Refine Route.Cut
noncomputable section
abbrev Scale := ℕ × ℕ × ℝ
abbrev Maps := Labels × Labels
abbrev Test := Scale × Maps × ℕ
def Model.param (G : Model) : Scale := (G.a.n,G.k,G.τ)
def low (a : Scale) (m : Maps) := Route.Refine.read a.1 m.1
def high (a : Scale) (m : Maps) := Route.Refine.read a.1 m.2 ∘ low a m
def mult (a : Scale) (e : Arc) := floor a.2.1 (e.2/a.2.2)
def keep (t : Test) (e : Arc) :=
  (!decide (low t.1 t.2.1 (L e)=low t.1 t.2.1 (R e))) &&
    decide (high t.1 t.2.1 (L e)=t.2.2) && decide (high t.1 t.2.1 (R e)=t.2.2)
def outer (a : Scale) (m : Maps) (e : Arc) :=
  if decide (high a m (L e)=high a m (R e)) then 0 else mult a e
def amount (a : Scale) (m : Maps) (l : List Arc) := (l.map (outer a m)).sum
def tuple (t : Test) (e : Arc) (j : ℕ) : Route.Edge :=
  (key e*2^t.1.2.1+j,low t.1 t.2.1 (L e),low t.1 t.2.1 (R e))
def parallel (t : Test) (e : Arc) := (List.range (mult t.1 e)).map (tuple t e)
def expand (t : Test) (l : List Arc) := (l.filter (keep t)).flatMap (parallel t)

structure Exact (G : Model) (r s : Owners) (m : Maps) : Prop where
  points : LabelsOK G.a.n G.X r m.1
  parts : LabelsOK G.a.n (names G.X r) s m.2

variable {G : Model} {H : SetE} {r s : Owners} {e : Arc} {m : Maps}
  {i j v : ℕ} {l : List Arc}

namespace Exact
variable (h : Exact G r s m)
include h
theorem low (hv : v ∈ G.X) : Layer.low G.param m v=r v := h.points _ hv
theorem high (hv : v ∈ G.X) : Layer.high G.param m v=s (r v) := by
  unfold Layer.high; rw [Function.comp_apply,h.low hv]; exact h.parts _ (name _ hv)
theorem keep (he : e ∈ G.E) (i : ℕ) :
    Layer.keep (G.param,m,i) e ↔ r (L e)≠r (R e) ∧ s (r (L e))=i ∧ s (r (R e))=i := by
  obtain ⟨hl,hr⟩ := G.ends _ he
  simp [Layer.keep,h.low hl,h.low hr,h.high hl,h.high hr,and_assoc]
theorem tuple (he : e ∈ G.E) (i : ℕ) : Layer.tuple (G.param,m,i) e=G.unit r e := by
  obtain ⟨hl,hr⟩ := G.ends _ he
  funext j; simp only [Layer.tuple,h.low hl,h.low hr]; rfl

variable (hn : l.Nodup) (hl : l.toFinset=H) (hs : H ⊆ G.E)
include hn hl hs
theorem amount : Layer.amount G.param m l=mass (active H (s ∘ r)) G.copies := by
  rw [Layer.amount,← List.sum_toFinset _ hn,hl,mass,active,sum_filter]
  apply sum_congr rfl
  intro e he
  obtain ⟨hu,hv⟩ := G.ends _ (hs he)
  simp only [outer,h.high hu,h.high hv,Function.comp_apply,decide_eq_true_eq,ne_eq]
  by_cases hh : s (r (L e))=s (r (R e)) <;> simp [hh]; rfl

omit hn in
theorem filter (i : ℕ) : (l.filter (Layer.keep (G.param,m,i))).toFinset=subgraph G r s H i := by
  ext e; rw [List.mem_toFinset,List.mem_filter,← List.mem_toFinset,hl]
  by_cases he : e ∈ H
  · rw [h.keep (hs he),graph_mem (hs he)]
  · exact iff_of_false (fun ha => he ha.1) (fun ha => he (graph_sub _ _ _ _ _ ha))

theorem expand (i : ℕ) : ListOf G r s i H (Layer.expand (G.param,m,i) l) := by
  let t := (G.param,m,i)
  let f := l.filter (Layer.keep t)
  have he : f.toFinset=subgraph G r s H i := h.filter hl hs i
  have hE (e : Arc) (ha : e ∈ f) : e ∈ G.E :=
    hs (hl ▸ List.mem_toFinset.mpr (List.mem_filter.mp ha).1)
  have heq : Layer.expand t l=f.flatMap (fun e => (List.range (G.copies e)).map (G.unit r e)) := by
    refine List.flatMap_congr fun e ha => ?_
    unfold parallel; rw [show Layer.tuple t e=G.unit r e from h.tuple (hE _ ha) i]; rfl
  change ListOf _ _ _ _ _ (Layer.expand t l)
  rw [heq]
  constructor
  · refine List.nodup_flatMap.mpr ⟨?_,show _ from (show f.Nodup from hn.filter _).imp_of_mem ?_⟩
    · intro e ha
      exact List.nodup_range.map (by
        intro j k hh
        have := congrArg Prod.fst hh
        simp [Model.unit] at this; exact this)
    · intro e g ha hb hn
      refine List.disjoint_left.mpr fun b h1 h2 => ?_
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h1
      obtain ⟨v,hv,hv'⟩ := List.mem_map.mp h2
      exact hn (Model.unique (hE _ hb) (hE _ ha) (List.mem_range.mp hv) (List.mem_range.mp hu)
        (congrArg Prod.fst hv')).1.symm
  · ext b
    rw [localUnits,← he]
    simp [List.mem_flatMap]
end Exact
end
end WM.Layer
