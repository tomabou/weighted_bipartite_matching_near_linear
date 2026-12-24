import WeightedMatching.Panel.Amortize

/-! Internal unit edges and extra mass on the endpoints of edges
leaving a piece. All degrees count occurrences, including the two
orientations of a loop. -/
namespace WM.Route.Shard
open Cut Finset

def external (J : Edges) (V : Verts) (v : ℕ) := degree J v - degree (induced J V) v
def full (J : Edges) (V : Verts) (θ : ℕ) (v : ℕ) := degree J v + θ*external J V v
def Covers (J : Edges) (V : Verts) (θ : ℕ) (m : Mass) :=
  ∀ v ∈ V, full J V θ v ≤ m v
def charged (m : Mass) (θ : ℕ) (B : Edges) : Mass := fun v => m v+θ*degree B v

variable {E J B : Edges} {V S U : Verts} {v θ : ℕ} {m : Mass} {e : Edge}

theorem induced_twice (J : Edges) (hs : S ⊆ V) : induced (induced J V) S = induced J S := by
  ext e; simp only [induced,mem_filter]; grind

theorem induced_eq (h : Closed V E) : induced E V = E := filter_true_of_mem h

theorem degree_eq (E : Edges) (v : ℕ) :
    degree E v = ∑ e ∈ E, ((if e.2.1=v then 1 else 0)+(if e.2.2=v then 1 else 0)) := by
  rw [degree,card_filter,card_filter,sum_add_distrib]

theorem degree_split (hc : Closed V E) (S : Verts) (v : ℕ) :
    degree (induced E S) v+degree (induced E (V \ S)) v+degree (border E S) v = degree E v := by
  simp only [degree_eq,border,induced,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨ha,hb⟩ := hc _ he
  by_cases h1 : e.2.1 ∈ S <;> by_cases h2 : e.2.2 ∈ S <;> simp [across,h1,h2,ha,hb]

theorem edge_split (hc : Closed V E) (S : Verts) :
    (induced E S).card+(induced E (V \ S)).card+cut E S=E.card := by
  rw [induced,induced,cut_eq,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  calc
    _ = ∑ _ ∈ E, (1:ℕ) := by
      refine sum_congr rfl fun e he => ?_
      obtain ⟨ha,hb⟩ := hc _ he
      by_cases h1 : e.2.1 ∈ S <;> by_cases h2 : e.2.2 ∈ S <;> simp [across,h1,h2,ha,hb]
    _ = _ := by simp

theorem degree_zero (h : Closed V E) (hv : v ∉ V) : degree E v = 0 := by
  rw [degree_eq]
  refine sum_eq_zero fun e he => ?_
  have h1 : e.2.1 ≠ v := fun h' => hv (h' ▸ (h _ he).1)
  have h2 : e.2.2 ≠ v := fun h' => hv (h' ▸ (h _ he).2)
  simp [h1,h2]

theorem degree_all (h : Closed V E) : volume (degree E) V = 2*E.card := by
  rw [← degree_sum]
  have he : ∀ e ∈ E, flag V e.2.1+flag V e.2.2=2 := by
    intro e he; simp [flag,(h _ he).1,(h _ he).2]
  rw [sum_congr rfl he]; simp [mul_comm]

theorem side_mass (hc : Closed V E) (S : Verts) :
    volume (degree (border E S)) (V \ S) = cut E S ∧
    volume (degree (border E S)) S = cut E S := by
  constructor <;> rw [← degree_sum,cut_eq,border,sum_filter] <;> refine sum_congr rfl fun e he => ?_
  all_goals
    obtain ⟨ha,hb⟩ := hc _ he
    by_cases h1 : e.2.1 ∈ S <;> by_cases h2 : e.2.2 ∈ S <;> simp [across,h1,h2,ha,hb,flag]

theorem volume_charged (m : Mass) (θ : ℕ) (B : Edges) (V : Verts) :
    volume (charged m θ B) V = volume m V + θ*volume (degree B) V := by
  simp only [volume,charged,sum_add_distrib,mul_sum]

theorem Covers.split (h : Covers J V θ m) (hs : S ⊆ V) :
    Covers J (V \ S) θ (charged m θ (border (induced J V) S)) ∧
    Covers J S θ (charged m θ (border (induced J V) S)) := by
  have hh (v : ℕ) := degree_split (induced_closed J V) S v
  simp only [induced_twice J hs,induced_twice J (show V \ S ⊆ V from sdiff_subset)] at hh
  have ha (v : ℕ) := degree_mono (induced_sub J V) v
  constructor
  · intro v hv
    have hs' := hh v
    rw [degree_zero (induced_closed J S) (mem_sdiff.mp hv).2] at hs'
    have he : external J (V \ S) v = external J V v + degree (border (induced J V) S) v := by
      have := ha v; unfold external; omega
    rw [full,he,mul_add,← add_assoc]; exact Nat.add_le_add_right (h v (mem_sdiff.mp hv).1) _
  · intro v hv
    have hs' := hh v
    rw [degree_zero (induced_closed J (V \ S)) (by simp [hv] : v ∉ V \ S)] at hs'
    have he : external J S v = external J V v + degree (border (induced J V) S) v := by
      have := ha v; unfold external; omega
    rw [full,he,mul_add,← add_assoc]; exact Nat.add_le_add_right (h v (hs hv)) _

end WM.Route.Shard
