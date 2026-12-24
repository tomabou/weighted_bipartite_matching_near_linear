import WeightedMatching.Game.Strategy

namespace WM.Route.Game
open Cut Finset
def numbered (l : Links) : List Edge := (List.range l.length).zip l
def graph (l : Links) := (numbered l).toFinset
def restrict (l : Links) (V : Verts) := l.filter fun e => decide (e.1 ∈ V ∧ e.2 ∈ V)
def bounded (l : Links) (d : ℕ) := ∀ v, (ends l).count v ≤ d

variable {V U S : Verts} {e : Edge} {l g : Links} {n d i : ℕ}

@[simp] theorem numbers (l : Links) : (numbered l).map Prod.fst = List.range l.length :=
  List.map_fst_zip (by simp)
@[simp] theorem edges (l : Links) : (numbered l).map Prod.snd = l := List.map_snd_zip (by simp)
@[simp] theorem length_numbered (l : Links) : (numbered l).length = l.length :=
  by simp [numbered]
theorem distinct (l : Links) : ((numbered l).map Prod.fst).Nodup := by rw [numbers]; exact List.nodup_range
theorem nodup (l : Links) : (numbered l).Nodup := (distinct _).of_map _
theorem numbered_mem (h : e ∈ numbered l) : e.1 < l.length ∧ e.2 ∈ l := by
  have hi := List.mem_map_of_mem (f := Prod.fst) h
  have he := List.mem_map_of_mem (f := Prod.snd) h
  rw [numbers,List.mem_range] at hi
  rw [edges] at he
  exact ⟨hi,he⟩

theorem graph_correct (hv : Fit n V) (h : Inside V l) (hl : l.length ≤ 2^n) :
    Greedy.Graph n V (numbered l) :=
  ⟨hv,nodup _,fun _ he => (numbered_mem he).1.trans_le hl,
    fun _ ha _ hb => List.inj_on_of_nodup_map (distinct l) ha hb,
    fun _ he => h _ (numbered_mem (List.mem_toFinset.mp he)).2⟩

theorem filter_count (l : Links) (f : Link → Bool) :
    ((graph l).filter fun e => f e.2).card = (l.filter f).length := by
  have hh : ((numbered l).map Prod.snd).filter f = l.filter f := by rw [edges]
  rw [List.filter_map] at hh
  rw [← hh,List.length_map,← List.toFinset_card_of_nodup ((nodup l).filter _),List.toFinset_filter]
  rfl

theorem graph_cost (l : Links) (S : Verts) : cut (graph l) S = cost l S :=
  filter_count _ (cross S)

theorem graph_degree (l : Links) (v : ℕ) : degree (graph l) v = (ends l).count v := by
  rw [degree,ends,List.count_append,List.count_eq_length_filter,List.count_eq_length_filter,
    List.filter_map,List.filter_map,List.length_map,List.length_map,Function.comp_def,Function.comp_def,
    ← filter_count,← filter_count]
  simp [beq_iff_eq]

theorem restrict_sub (l : Links) (V : Verts) : (restrict l V).Sublist l := List.filter_sublist

theorem restrict_inside (l : Links) (V : Verts) : Inside V (restrict l V) :=
  fun _ he => of_decide_eq_true (List.mem_filter.mp he).2

theorem cost_sub (h : l.Sublist g) (S : Verts) : cost l S ≤ cost g S := (h.filter _).length_le

theorem bounded.sub (h : bounded g d) (hl : l.Sublist g) : bounded l d :=
  fun v => (List.Sublist.count_le v ((hl.map Prod.fst).append (hl.map Prod.snd))).trans (h v)

theorem History.bounded (h : History V i g) : Game.bounded g i := by
  induction h with
  | nil => simp [Game.bounded,ends]
  | add _ hc ih =>
    intro v
    have hh := ih v
    have hl := List.nodup_iff_count_le_one.mp hc.nodup v
    simp only [ends,List.map_append,List.count_append] at hh hl ⊢
    omega

theorem cut_induced (g : Links) (U A : Verts) :
    cut (induced (graph g) U) A = cost (restrict g U) A := by
  have he : ((graph g).filter fun e => decide (e.2.1 ∈ U ∧ e.2.2 ∈ U) && cross A e.2).card =
      (g.filter fun e => decide (e.1 ∈ U ∧ e.2 ∈ U) && cross A e).length :=
    filter_count _ (fun e => decide (e.1 ∈ U ∧ e.2 ∈ U) && cross A e)
  simpa [cut,border,induced,cost,restrict,filter_filter,List.filter_filter,cross,across,Bool.and_comm]
    using he

theorem bounded.degrees (h : bounded l d) (V : Verts) : Degrees V (graph l) unit d := by
  intro v _
  rw [graph_degree,unit,mul_one]; exact h v

end WM.Route.Game
