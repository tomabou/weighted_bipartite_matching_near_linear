import WeightedMatching.Route.Advance

/-! Work already performed in each row, charged either to the global
row budget or to slots already consumed at that vertex. -/
namespace WM.Route
open Machine Trie
variable {x : Settings} {V : Verts} {E : Edges} {l z : Source} {t : Slots} {s : State}
  {i v B : ℕ} {a : Token} {d : Dart} {p : Path} {r : Rows}

def spent (x : Settings) (r : Rows) (i : ℕ) :=
  ht x r i * ((row x i).length+1) + (row x i).length - (left x r i).length
def total (x : Settings) (V : Verts) (r : Rows) := ∑ v ∈ V, spent x r v
def progress (x : Settings) (V : Verts) (l : Source) (s : State) :=
  2*total x V (rows s)+(stack s).length+(height x+2)*(l.length-(todo s).length)

theorem LogOf.sum {f : Flow} {r : List Shipment} (h : LogOf x V E f r) :
    ∑ v ∈ V, (used r v).length = r.length := by
  induction h with
  | nil => simp [used]
  | @add f s a b p _ _ hb _ _ _ ih =>
    have he : ∀ v, (used ((a,b,p)::s) v).length =
        (used s v).length + if b.1 = v then 1 else 0 := by
      intro v
      by_cases h : b.1 = v <;> simp [used,endOf,h]
    simp only [he,Finset.sum_add_distrib,ih,Finset.sum_ite_eq,hb,if_true,List.length_cons]

theorem Ok.count (h : Ok x V E l t s) :
    (todo s).length + ((lost s).length + (sent s).length) = l.length := by
  simpa only [List.length_append,List.length_map] using h.supply.length_eq

theorem Ok.total_le (h : Ok x V E l t s) (hb : Budget x V t B) :
    total x V (rows s) ≤ (height x+2)*(B+2*l.length) := by
  obtain ⟨b,hh,hb⟩ := hb
  have hs : ∑ v ∈ V, (b v + 2*(used (sent s) v).length) ≤ B+2*l.length := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,h.actions.sum]
    have := h.count; omega
  apply le_trans _ (Nat.mul_le_mul_left (height x+2) hs)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  by_cases he : slots x (room s) v = []
  · have hu := hb v hv
    rw [h.demand v hv,he,List.append_nil,List.length_reverse] at hu
    apply le_trans _ (Nat.mul_le_mul_left _ hu)
    have hm := Nat.mul_le_mul_right ((row x v).length+1) (h.valid.bound v hv)
    rw [show height x+2 = height x+1+1 from rfl,Nat.succ_mul]
    unfold spent
    omega
  · simp only [spent,ht,left,h.fresh v hv he,zero_mul,zero_add,Nat.sub_self,Nat.zero_le]

theorem Ok.progress_lt (h : Ok x V E l t s) (hb : Budget x V t B)
    (hl : ∀ a ∈ l, a.1 ∈ V) (hz : todo s = a::z) :
    progress x V l s + 1 < fuel (height x) B l.length := by
  have ha := hl _ ((h.tail hz).mem_iff.mp List.mem_cons_self)
  have hs := (h.path _ _ hz).order.1
  have hd := h.valid.bound _ ha
  have hm := Nat.mul_le_mul_left (height x+2) (show l.length-(todo s).length+1 ≤ l.length by
    have := h.count
    rw [hz,List.length_cons] at *
    omega)
  rw [Nat.mul_succ] at hm
  have hv := Nat.mul_le_mul_left 2 (h.total_le hb)
  unfold progress fuel
  omega

theorem total_change {r' : Rows} (hv : v ∈ V)
    (he : ∀ i ∈ V, i ≠ v → spent x r' i = spent x r i)
    (ht : spent x r' v = spent x r v+1) : total x V r' = total x V r+1 := by
  have h : ∀ i ∈ V.erase v, spent x r' i = spent x r i :=
    fun i hi => he i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1
  unfold total
  rw [← Finset.sum_erase_add _ _ hv,← Finset.sum_erase_add V (spent x r) hv,
    Finset.sum_congr rfl h,ht,add_assoc]

variable (g : Layout x V E)
include g

theorem skip_increases (h : Ok x V E l t s) (hi : i ∈ V)
    (hr : left x (rows s) i = d::p) :
    total x V (skip x (rows s) i) = total x V (rows s)+1 := by
  apply total_change hi
  · intro v hv hn
    rw [spent,ht_skip g _ hi hv,left_skip g _ hi hv,if_neg hn]; rfl
  · have hh := (h.valid.rowOK _ hi).length_le
    rw [spent,ht_skip g _ hi hi,left_skip g _ hi hi,if_pos rfl,spent,hr,
      List.tail_cons,List.length_cons]
    rw [hr,List.length_cons] at hh; omega

theorem raise_increases (r : Rows) (hi : i ∈ V) (hr : left x r i = []) :
    total x V (raise x r i) = total x V r+1 := by
  apply total_change hi
  · intro v hv hn
    rw [spent,ht_raise g _ hi hv,left_raise g _ hi hv,if_neg hn,if_neg hn]; rfl
  · rw [spent,ht_raise g _ hi hi,left_raise g _ hi hi,if_pos rfl,if_pos rfl,spent,hr,
      List.length_nil,Nat.succ_mul]
    omega

end WM.Route
