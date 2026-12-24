import WeightedMatching.Cut.Labels

namespace WM.Route.Cut
open Finset Trie

def freq (l : Source) : Mass := fun v => (segment Prod.fst l v).length
def free (x : Settings) (t : Slots) : Mass := fun v => (slots x t v).length
def Within (V : Verts) (l : Source) := ∀ a ∈ l, a.1 ∈ V

variable {x : Settings} {V U A : Verts} {E : Edges} {l r : Source} {t : Slots} {s : State}
  {R j k v : ℕ} {m : Mass} {a : Token} {y : List Shipment}

theorem freq_cons (a : Token) (l : Source) (v : ℕ) :
    freq (a::l) v = freq l v + if a.1 = v then 1 else 0 := by
  by_cases h : a.1 = v <;> simp [freq,segment,h]

theorem freq_volume (l : Source) (A : Verts) :
    (volume (freq l) A:ℤ) = weight (indic A) l := by
  induction l with
  | nil => simp [volume,freq,segment,weight]
  | cons a l ih =>
    rw [volume] at ih ⊢
    simp only [freq_cons,sum_add_distrib,sum_ite_eq,Nat.cast_add,ih]
    by_cases h : a.1 ∈ A <;> simp [weight,indic,h,add_comm]

theorem freq_total (h : Within V l) : volume (freq l) V = l.length := by
  induction l with
  | nil => simp [volume,freq,segment]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hr := ih fun _ hm => h _ (List.mem_cons_of_mem _ hm)
    simp only [volume,freq_cons,sum_add_distrib,sum_ite_eq,ha,if_true,List.length_cons] at hr ⊢
    rw [hr]

theorem freq_perm (h : l.Perm r) : freq l = freq r := by
  funext v; exact (h.filter _).length_eq

theorem freq_append (l r : Source) (v : ℕ) :
    freq (l++r) v = freq l v + freq r v := by simp [freq,segment]

theorem freq_used (y : List Shipment) (v : ℕ) :
    freq (y.map endOf) v = (used y v).length := by
  simp [freq,segment,used,List.filter_map,Function.comp_def]

theorem start_count (h : Ok x V E l t s) (v : ℕ) :
    freq l v = freq (todo s) v + freq (lost s) v + freq ((sent s).map startOf) v := by
  rw [← freq_perm h.supply,freq_append,freq_append,add_assoc]

theorem end_count (h : Ok x V E l t s) (hv : v ∈ V) :
    free x t v = freq ((sent s).map endOf) v + free x (room s) v := by
  rw [free,h.demand _ hv,List.length_append,List.length_reverse,freq_used]; rfl

theorem end_total (h : Ok x V E l t s) :
    volume (free x t) V = (sent s).length + volume (free x (room s)) V := by
  rw [volume,sum_congr rfl (fun v hv => end_count h hv),sum_add_distrib,← volume,
    freq_total (V := V) (l := (sent s).map endOf) (by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact (h.actions.entries _ hb).2.1),List.length_map]
  rfl

theorem lost_inside (hl : Within V l) (h : Ok x V E l t s) :
    Within (layer V (high x s) 0) (lost s) := by
  intro a ha
  exact mem_filter.mpr ⟨hl a (h.supply.mem_iff.mp (by simp [ha])),(high0 h ha).le⟩

theorem low_total (h : Ok x V E l t s) :
    volume (free x (room s)) (layer V (low x s) 0) = volume (free x (room s)) V := by
  apply sum_filter_of_ne
  intro v hv he
  exact (low0 h hv (fun hh => he (by simp [free,hh]))).le

theorem start_flux (g : Layout x V E) (h : Ok x V E l t s) (A : Verts) :
    flowOut E (net x (flow s)) A ≤ (volume (freq l) A:ℤ) := by
  change test x E (flow s) (grad (indic A)) ≤ _
  rw [h.actions.balance g,← freq_volume,← freq_volume]
  have : volume (freq ((sent s).map startOf)) A ≤ volume (freq l) A := by
    exact sum_le_sum fun v _ => by rw [start_count h]; omega
  omega

theorem end_flux (g : Layout x V E) (h : Ok x V E l t s) (ha : A ⊆ V) :
    flowOut E (back x s) A ≤ (volume (free x t) A:ℤ) := by
  rw [flow_back,h.actions.balance g,← freq_volume,← freq_volume]
  have : volume (freq ((sent s).map endOf)) A ≤ volume (free x t) A := by
    exact sum_le_sum fun v hv => by rw [end_count h (ha hv)]; omega
  omega

theorem occupied (h : Ok x V E l t s) (hj : j ≤ height x) :
    volume (free x t) (layer V (high x s) j) ≤ l.length := by
  have hh : volume (free x t) (layer V (high x s) j) =
      volume (fun v => (used (sent s) v).length) (layer V (high x s) j) := by
    apply sum_congr rfl
    intro v hv
    rw [free,h.demand _ (layer_sub _ _ _ hv),saturated h hj hv,
      List.append_nil,List.length_reverse]
  rw [hh]
  have := h.count
  exact (volume_mono _ (layer_sub _ _ _)).trans (h.actions.sum.trans_le (by omega))

end WM.Route.Cut
