import WeightedMatching.Root.Graph
namespace WM.Root
open Scale Finset
open Save (Gains)
open Atlas (net)
noncomputable section

def Priced (G : Graph) (n : ℕ) (S : State) (g : Gains) :=
  ∀ z, Flow.gain n g z=(bipartite G).gain S.live S.w (Direct.split z)

variable {G : Graph} {n w L M K j : ℕ} {S : State} {g : Gains} {k : ℝ}
  {q : Oracle.Q} {y : Oracle.Answer}

theorem Priced.asked (h : Priced G n S g) (hs : Simple G) (hv : S.live ⊆ (bipartite G).edges)
    {X : Group} (hx : Full (bipartite G) X) (hm : X ⊆ S.live) :
    Oracle.Asked (image G.r S) n g := by
  let Y := X.image (paint G.r S)
  have hi := injective hs hv
  refine ⟨fun u => indicator Y u-u.2,fun z => ?_⟩
  rw [h,hx.gain_eq hm,dot,dot,image,sum_image hi]
  apply sum_congr rfl; intro e he
  have heq : paint G.r S e ∈ Y ↔ e ∈ X := by
    refine ⟨fun p => ?_,mem_image_of_mem _⟩
    obtain ⟨f,hf,hq⟩ := mem_image.mp p
    exact hi (hm hf) he hq ▸ hf
  simp only [indicator,heq]; rfl

theorem res_eq (hs : Simple G) (hv : S.live ⊆ (bipartite G).edges) (z : Vec ℕ) :
    (net (image G.r S)).R z=norm S.live S.w ((bipartite G).res (Direct.split z)) := by
  change (∑ a ∈ image G.r S, a.2*|(net (image G.r S)).res z a|)=_
  rw [image,sum_image (injective hs hv)]; rfl
theorem tv_eq (hs : Simple G) (hv : S.live ⊆ (bipartite G).edges) (z : Vec ℕ) :
    (net (image G.r S)).tv z=norm S.live S.w ((bipartite G).B (Direct.split z)) := by
  change (∑ a ∈ image G.r S, a.2*|Atlas.ends.B z a|)=_
  rw [image,sum_image (injective hs hv)]; rfl

structure Response (G : Graph) (K : ℕ) (S : State) (q : Oracle.Q) (y : Oracle.Answer) : Prop where
  answer : Answer (bipartite G) K S (view q)
  value : y.1=q.gamma
  gain : y.2.1=(bipartite G).gain S.live S.w (Direct.split q.d)
  cost : y.2.2.1=q.J
  nonneg : 0≤q.gamma

theorem Priced.reply (hg : Priced G n S g) (a : Layout G n w L M K)
    (hv : Valid (bipartite G) M K S) (hk : k≤K)
    (hy : Oracle.Reply (image G.r S) n g k q y) : Response G K S q y := by
  have hp := (a.allowed hv).toRegular.pos
  have hz := hy.oracle.weaken hp hk
  have h₁ := hz.price
  have h₂ := hz.cut
  have hc : y.2.1=Flow.gain n g q.d := congrArg (fun t : Oracle.Answer => t.2.1) hy.value
  refine ⟨⟨⟨?_,?_⟩,⟨h₂.pos,?_,?_,?_⟩⟩,congrArg Prod.fst hy.value,(hc.trans (hg _)),
    congrArg (fun t : Oracle.Answer => t.2.2.1) hy.value,(hp.R _).trans h₁.upper⟩
  · exact (res_eq a.simple hv.sub q.p).symm.trans_le h₁.upper
  · intro z
    have hh := h₁.approx (Direct.merge z)
    rw [res_eq a.simple hv.sub,Direct.split_merge] at hh
    exact hh
  · exact h₂.nonneg.trans_eq (hg q.d)
  · exact (tv_eq a.simple hv.sub q.d).symm.trans_le h₂.upper
  · intro z
    have hh := h₂.approx (Direct.merge z)
    rw [hg,hg,tv_eq a.simple hv.sub,Direct.split_merge] at hh
    exact hh

end
end WM.Root
