import WeightedMatching.Block.Theorem

namespace WM.Route.Patch
open Cut Panel Finset Machine Machine.Code
open Block (Setup)
variable {a : Setup} {V : Verts} {E J : Edges} {m : Mass} {x : Panel.Part}
  {e : Edge} {l : List Edge}

def due (a : Setup) := changeFee a.p a.g a.d
def cash (a : Setup) := balance a.p a.g a.d
def charged (m : Mass) (E : Edges) : Mass := fun v => m v+degree E v

theorem charged_insert (m : Mass) (he : e ∉ E) : charged m (insert e E)=endpoints (charged m E) e := by
  funext v
  simp only [charged,endpoints,increase,Shard.degree_eq,sum_insert he,eq_comm (a := v) (b := e.2.1),
    eq_comm (a := v) (b := e.2.2)]; omega

theorem split_degree (hd : Disjoint E J) (v : ℕ) : degree (E ∪ J) v = degree E v + degree J v := by
  simp only [Shard.degree_eq,sum_union hd]

theorem fit_sub {n : ℕ} (h : Journal.Fit n J) (he : E ⊆ J) : Journal.Fit n E :=
  ⟨fun _ hv => h.1 _ (he hv),fun _ hv _ hw => h.2 _ (he hv) _ (he hw)⟩

theorem link (a : Setup) (h : Panel.Valid a.p a.d V E m x) (hl : l.Nodup)
    (hd : Disjoint E l.toFinset) (hk : Journal.Fit a.n (E ∪ l.toFinset))
    (hc : Closed V l.toFinset) :
    Panel.Valid a.p a.d V (E ∪ l.toFinset) (charged m l.toFinset) (Shard.load x l) ∧
    Shard.P.load.time (x,l)+cash a (Shard.load x l) ≤ cash a x+due a*l.length+10 := by
  let F := fun r : List Edge => l.toFinset \ r.toFinset
  let I := fun r y => Panel.Valid a.p a.d V (E ∪ F r) (charged m (F r)) y
  have hz : I l x := by
    unfold I F; rw [sdiff_self,show (⊥ : Edges) = ∅ from rfl,Finset.union_empty]
    exact h.ext (by intros; simp [charged,degree])
  obtain ⟨ho,ht⟩ := scan_rate arg.snd arg.fst (arg.snd.seq Panel.P.link) (x,l) I
    (cash a) (edit a.p a.d+2*extra a.p a.g a.d+10) hz (by
      intro e r hs y hy
      have he : e ∈ l.toFinset := List.mem_toFinset.mpr (hs.subset List.mem_cons_self)
      have hn : e ∉ r.toFinset := by
        rw [List.mem_toFinset]; exact (List.nodup_cons.mp (hs.sublist.nodup hl)).1
      have hx : e ∉ F (e::r) := by simp [F]
      have hu : insert e (F (e::r)) = F r := by
        ext u; by_cases h : u=e <;> simp [F,h,he,hn]
      have hw : e ∉ E := fun h' => disjoint_left.mp hd h' he
      have hh : e ∉ E ∪ F (e::r) := by simp [hx,hw]
      have hf : Journal.Fit a.n (insert e (E ∪ F (e::r))) := by
        rw [← union_insert,hu]
        exact fit_sub hk (union_subset_union Subset.rfl sdiff_subset)
      obtain ⟨hv,hw⟩ := hc _ he
      obtain ⟨hh,hb⟩ := Panel.Valid.link hy a.ok.toRules hv hw hh hf
      have := Panel.P.link_time a.ok.toRules hy hv hw
      refine ⟨?_,by unfold cash; scalar_time; omega⟩
      unfold I; rw [← hu,charged_insert _ hx,union_insert]; exact hh)
  simp only [I,F,List.toFinset_nil,sdiff_empty] at ho
  exact ⟨ho,ht.trans (by scalar_time; unfold due changeFee; ring_nf; omega)⟩

theorem volume_charged (hc : Closed V E) (m : Mass) :
    volume (charged m E) V = volume m V+2*E.card := by
  simp only [charged,volume,sum_add_distrib]
  rw [← Shard.degree_all hc]; rfl

end WM.Route.Patch
