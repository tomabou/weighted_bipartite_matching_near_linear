import WeightedMatching.Root.Oracle

/-! Gain increments use the same old and new lists as the edge
changes. The initialization takes the difference between a perfect
matching and the full list of unit coefficients. -/
namespace WM.Root
open Scale Finset
open Flow (effect legal gain applyAll Changes)
open Layer (Arc SetE)
open Oracle (Arcs)
noncomputable section

def both (a : ℝ) (e : Arc) : Changes := [(Layer.L e,a*e.2),(Layer.R e,0-a*e.2)]
def shifts (a : ℝ) (l : Arcs) := l.flatMap (both a)
def balance (p : Delta.Edits) := shifts 1 p.1 ++ shifts (0-1) p.2
def initial (n r : ℕ) (P : ListE) (l : Arcs) : Save.Gains :=
  applyAll n .empty (balance (graph r P,l))
def value (q : Vec ℕ) (e : Arc) := e.2*Atlas.ends.B q e
def linear (n : ℕ) (l : Arcs) :=
  ∀ e ∈ l, Layer.L e<2^n ∧ Layer.R e<2^n
def legalEdit (n : ℕ) (p : Delta.Edits) := linear n p.1 ∧ linear n p.2

variable {n w L M K : ℕ} {G : Graph} {S T : State} {g : Save.Gains} {l : Arcs} {p : Delta.Edits}
  {P : ListE}
theorem shifts_length (a : ℝ) (l : Arcs) : (shifts a l).length=2*l.length := by
  induction l with
  | nil => simp [shifts]
  | cons e l ih =>
    rw [shifts,List.flatMap_cons,List.length_append,← shifts,ih,List.length_cons]
    simp [both,Nat.mul_succ,Nat.add_comm]
theorem balance_length (p : Delta.Edits) : (balance p).length=2*Delta.cost p := by
  rw [balance,List.length_append,shifts_length,shifts_length,Delta.cost,Nat.mul_add]

theorem shifts_legal (hl : linear n l) (a : ℝ) : legal n (shifts a l) := by
  intro v hv
  obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp hv
  rcases (show v=(Layer.L e,a*e.2) ∨ v=(Layer.R e,0-a*e.2) by simpa [both] using hm) with rfl|rfl
  · exact (hl e he).1
  · exact (hl e he).2
theorem legalEdit.legal (h : legalEdit n p) : legal n (balance p) :=
  Flow.legal_append.mpr ⟨shifts_legal h.1 _,shifts_legal h.2 _⟩

theorem shifts_effect (q : Vec ℕ) (a : ℝ) (l : Arcs) :
    effect q (shifts a l)=a*(l.map (value q)).sum := by
  induction l with
  | nil => simp [effect,shifts]
  | cons e l ih =>
    rw [shifts,List.flatMap_cons,Flow.effect_append,← shifts,ih,List.map_cons,List.sum_cons]
    simp only [effect,both,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,value,Atlas.ends,Tree.Ends.B]
    ring
theorem balance_effect (q : Vec ℕ) (p : Delta.Edits) :
    effect q (balance p)=(p.1.map (value q)).sum - (p.2.map (value q)).sum := by
  rw [balance,Flow.effect_append,shifts_effect,shifts_effect]; ring

theorem Layout.linear (a : Layout G n w L M K) (hs : P ⊆ G.edges) :
    linear n (graph G.r P) := by
  intro x hx; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx; exact a.ends (hs he)
theorem Layout.legal (a : Layout G n w L M K)
    (hs : Valid (bipartite G) M K S) (ht : Valid (bipartite G) M K T)
    (hd : Delta.Valid (image G.r S) (image G.r T) p) : legalEdit n p :=
  ⟨fun _ he => ⟨((a.allowed hs).data _ (hd.delete_mem he)).left,
    ((a.allowed hs).data _ (hd.delete_mem he)).right⟩,
   fun _ he => ⟨((a.allowed ht).data _ (hd.insert_mem he)).left,
    ((a.allowed ht).data _ (hd.insert_mem he)).right⟩⟩

theorem graph_sum (G : Graph) (P : ListE) (hp : P.Nodup) (q : Vec ℕ) :
    ((graph G.r P).map (value q)).sum=∑ e ∈ P.toFinset, (bipartite G).B (Direct.split q) e := by
  rw [List.sum_toFinset _ hp,graph,List.map_map]
  simp only [Function.comp_def,value,arc,one_mul]; rfl

theorem Layout.initial (a : Layout G n w L M K) (hp : Perfect G P) :
    Priced G n (Scale.State.start (bipartite G)) (initial n G.r P (graph G.r G.edges)) := by
  have h : legalEdit n (graph G.r P,graph G.r G.edges) :=
    ⟨a.linear hp.sub,a.linear (List.Subset.refl _)⟩
  intro q
  have he : gain n .empty q=0 := by simp [gain,dot,Gain.price,Trie.price,Trie.lookup]
  rw [Root.initial,Flow.plus_all h.legal,he,zero_add,balance_effect,
    graph_sum G P hp.toMatching.nodup,graph_sum G G.edges G.nodup,(full_of_perfect hp).balance]
  simp only [System.gain,Scale.State.start,dot,one_mul]; rfl

theorem difference {E F : SetE} (h : Delta.Valid E F p) (q : Vec ℕ) :
    effect q (balance p)=∑ e ∈ E, value q e - ∑ e ∈ F, value q e := by
  rw [balance_effect,← List.sum_toFinset _ h.old,← List.sum_toFinset _ h.new]
  have hh := sum_sdiff h.left (f:=value q)
  have hh' := sum_sdiff h.right (f:=value q)
  rw [h.remain] at hh
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← hh,← hh']; abel)

theorem paint_sum (hs : Simple G) (hv : S.live ⊆ (bipartite G).edges) (q : Vec ℕ) :
    ∑ e ∈ image G.r S, value q e=dot S.live S.w ((bipartite G).B (Direct.split q)) := by
  rw [image,sum_image (injective hs hv)]; rfl

theorem Priced.updated (hg : Priced G n S g) (a : Layout G n w L M K)
    (hs : Valid (bipartite G) M K S) (ht : Valid (bipartite G) M K T)
    (hd : Delta.Valid (image G.r S) (image G.r T) p) :
    Priced G n T (applyAll n g (balance p)) := by
  intro q
  rw [Flow.plus_all (a.legal hs ht hd).legal,hg,difference hd,paint_sum a.simple hs.sub,
    paint_sum a.simple ht.sub,System.gain,System.gain]
  abel
end
end WM.Root
