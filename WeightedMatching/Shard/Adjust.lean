import WeightedMatching.Shard.Allocate
namespace WM.Route.Shard
open Cut Repair Panel Finset Trie Machine Machine.Code
noncomputable section

variable {p : Rule} {V S U : Verts} {E J : Edges} {m : Mass} {g d θ v n : ℕ} {e : Edge}
  {x y : Panel.Part} {s : Scene} {w : List ℕ} {l : List (ℕ × ℕ)}

def addCost (p : Rule) (g d θ : ℕ) := 3000*(bitsOf p+1)*(d+1)+56*θ+extra p g d*θ+150

theorem infl_cons (m : Mass) (θ v : ℕ) (l : List ℕ) :
    infl m θ (v::l) = infl (increase m v θ) θ l := by
  funext u
  by_cases he : v = u
  · simp [he,infl,increase,mul_add]; omega
  · simp [he,Ne.symm he,infl,increase]

theorem allocate_spec (hp : Rules p g d) (h : Panel.Valid p d V E m x)
    (hw : ∀ v ∈ w, v ∈ V) (θ : ℕ) :
    Panel.Valid p d V E (infl m θ w) (allocate x θ w) ∧
    P.allocate.time (x,θ,w)+balance p g d (allocate x θ w) ≤
      balance p g d x+(addCost p g d θ-70)*w.length+10 := by
  let I := fun r a => ∃ m', Panel.Valid p d V E m' a ∧ infl m' θ r = infl m θ w
  unfold P.allocate
  obtain ⟨ho,ht⟩ := scan_rate arg.snd.snd arg.fst
    ((arg.snd.fst.pair (arg.snd.snd.pair arg.fst.snd.fst)).seq Panel.P.grow) (x,θ,w)
    I (balance p g d) (3000*(bitsOf p+1)*(d+1)+56*θ+extra p g d*θ+50)
    ⟨m,h,rfl⟩ (by
      intro v r hr a ha
      obtain ⟨m',hy,he⟩ := ha
      have hv := hw v (hr.subset List.mem_cons_self)
      obtain ⟨hh,hb⟩ := hy.grow hp hv θ
      have := Panel.P.grow_time hy v θ
      rw [infl_cons] at he
      exact ⟨⟨_,hh,he⟩,by scalar_time; omega⟩)
  refine ⟨?_,ht.trans ?_⟩
  · obtain ⟨m',hy,he⟩ := ho
    rw [← he]; exact hy.ext (by intros; simp [infl])
  · unfold addCost; scalar_time
    have : 6+(3000*(bitsOf p+1)*(d+1)+56*θ+extra p g d*θ+50) ≤ addCost p g d θ-70 := by
      unfold addCost; omega
    have := Nat.mul_le_mul_right w.length this
    unfold addCost at this; omega

theorem adjust_spec (hp : Rules p g d)
    (ha : Panel.Valid p d (V \ S) (induced E (V \ S)) m x)
    (hb : Panel.Valid p d S (induced E S) m y)
    (hl : Pairing V S (border E S) l) (θ : ℕ) :
    let t := adjust θ (x,y) l
    let m' := charged m θ (border E S)
    Panel.Valid p d (V \ S) (induced E (V \ S)) m' t.1 ∧
    Panel.Valid p d S (induced E S) m' t.2 ∧
    P.adjust.time (θ,(x,y),l)+balance p g d t.1+balance p g d t.2 ≤
      balance p g d x + balance p g d y + 2*addCost p g d θ *cut E S + 100 := by
  obtain ⟨he,hf⟩ := adjusted θ m hl
  obtain ⟨hx,h1⟩ := allocate_spec hp ha hl.left θ
  obtain ⟨hy,h2⟩ := allocate_spec hp hb hl.right θ
  refine ⟨hx.ext he,hy.ext hf,?_⟩
  rw [List.length_map] at h1 h2
  rw [cut,← hl.size]
  have h0 : addCost p g d θ - 70 + 70 = addCost p g d θ := Nat.sub_add_cancel (by
    unfold addCost; omega)
  have ht := congrArg (·*l.length) h0
  have h3 := map_le (W := ℝ) arg.snd.snd arg.snd.fst (θ,(x,y),l) 5
    (by intros; scalar_time; omega)
  have h4 := map_le (W := ℝ) arg.snd.snd arg.snd.snd (θ,(x,y),l) 5
    (by intros; scalar_time; omega)
  unfold P.adjust adjust; scalar_time
  simp only [arg,snd,fst,time_seq,time_atom,WM.Machine.Op.steps] at h3 h4
  dsimp only at ht
  rw [add_mul] at ht; ring_nf at *; omega

end
end WM.Route.Shard
