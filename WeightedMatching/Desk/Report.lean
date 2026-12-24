import WeightedMatching.Desk.Rep

/-! Thresholding is performed in each forest. The list of returned
addresses is converted to a list of original edge records. -/
namespace WM.Desk
open Root Finset
open Forest (colors)
noncomputable section

def unit (b h : ℕ) (K : ℝ) := Scale.eta K / (colors b h).card
def dummy : Cell := ((0,0,0,0),0,0)
def fetch (w : ℕ) (v : File) (i : ℕ) := (Trie.get w v i).getD dummy
def decode (w : ℕ) (v : File) (l : List ℕ) := l.map fun i => (fetch w v i).1
def report (w m : ℕ) {h : ℕ} (x : Mem h) := decode w x.2 (Forest.collect (w,m,x.1))

structure Lists (H : Group) (l : ListE) : Prop where
  unique : l.Nodup
  exact : l.toFinset=H
variable {G : Graph} {w b h m : ℕ} {K : ℝ} {S : State} {u : Cells} {s : Cable.Scene}
  {x : Mem h} {e : Item} {H : Group} {l : ListE}

theorem Lists.mem (hl : Lists H l) : e ∈ l ↔ e ∈ H := by rw [←hl.exact,List.mem_toFinset]
theorem Lists.length (hl : Lists H l) : l.length=H.card := by
  rw [← hl.exact,List.toFinset_card_of_nodup hl.unique]

theorem count (hb : 0<b) (h : ℕ) : 0<(colors b h).card := by
  rw [colors,card_range]; exact pow_pos hb _
theorem unit_iff (hb : 0<b) {a : ℝ} (ha : 0<a) (v : ℝ) :
    0≤0-unit b h K/a+v ↔ Scale.eta K≤(colors b h).card*a*v := by
  have hp : (0:ℝ)<(colors b h).card := by exact_mod_cast count hb h
  rw [zero_sub,add_comm,← sub_eq_add_neg,sub_nonneg,div_le_iff₀ ha,unit,div_le_iff₀ hp]
  exact iff_of_eq (congrArg (Scale.eta K ≤ ·) (by ring))

theorem Rep.fetch {t : ℝ} (hx : Rep G w b t S u s x) (he : e ∈ S.live) :
    fetch w x.2 (loc G.r e)=entry S u e := by rw [Desk.fetch,hx.present _ he]; rfl

theorem Rep.records (hx : Rep G w b (unit b h K) S u s x) (hb : 0<b)
    (hp : ∀ e ∈ S.live, 0<S.w e) (hr : Batch.Reports K (colors b h) S u H) :
    Forest.Records w b h (H.image (loc G.r)) x.1 := by
  obtain ⟨D,hh,hD⟩ := hx.holds
  refine ⟨s,_,D,hh,aligned w (unit b h K) x.2,fun i => ?_⟩
  rw [Forest.eligible_at (aligned w (unit b h K) x.2),mem_image]
  constructor
  · rintro ⟨hi,v,hv,c,hc,hm⟩
    have ht : ∃ e ∈ S.live, loc G.r e=i := by
      by_contra hn
      have ha : Vacant G S i := fun e he heq => hn ⟨e,he,heq⟩
      simp [raws,hx.absent _ hi ha] at hv
    obtain ⟨e,he,rfl⟩ := ht
    have heq : 0-unit b h K/S.w e=v := by
      simp only [raws,hx.present e he,Option.map_some,Option.some.injEq,
        threshold,entry,Prod.mk.injEq] at hv
      exact hv.2
    rw [← heq,hD _ he] at hm
    exact ⟨e,(hr e).mpr ⟨he,c,hc,(unit_iff hb (hp e he) _).mp hm⟩,rfl⟩
  · rintro ⟨e,he,rfl⟩
    obtain ⟨he',c,hc,hm⟩ := (hr e).mp he
    refine ⟨hx.index he',0-unit b h K/S.w e,?_,c,hc,?_⟩
    · rw [raws,hx.present e he']; rfl
    · rw [hD _ he']; exact (unit_iff hb (hp e he') _).mpr hm

theorem Rep.decode {t : ℝ} (hx : Rep G w b t S u s x) (hs : H ⊆ S.live)
    {l : List ℕ} (hl : Forest.lists (H.image (loc G.r)) l) : Lists H (decode w x.2 l) := by
  have aux (i : ℕ) (hi : i ∈ l) : (Desk.fetch w x.2 i).1 ∈ H ∧ loc G.r (Desk.fetch w x.2 i).1=i := by
    have hh := List.mem_toFinset.mpr hi; rw [hl.2] at hh
    obtain ⟨e,he,rfl⟩ := mem_image.mp hh
    rw [hx.fetch (hs he)]; exact ⟨he,rfl⟩
  constructor
  · apply hl.1.map_on
    intro i hi j hj he
    exact (aux i hi).2.symm.trans ((congrArg (loc G.r) he).trans (aux j hj).2)
  · ext e; rw [Desk.decode,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact (aux _ hi).1
    · intro he
      refine ⟨loc G.r e,?_,by rw [hx.fetch (hs he)]; rfl⟩
      apply List.mem_toFinset.mp; rw [hl.2]; exact mem_image_of_mem _ he

theorem Rep.report (hx : Rep G w b (unit b h K) S u s x) (hb : 0<b)
    (hp : ∀ e ∈ S.live, 0<S.w e) (hm : S.live.card≤m) :
    ∃ H, Batch.Reports K (colors b h) S u H ∧ Lists H (report w m x) ∧
      (Forest.P.collect h).time (w,m,x.1) ≤ Forest.price w b h*(H.card+1)+40 := by
  classical
  let H := S.live.filter fun e => ∃ c ∈ colors b h,
    Scale.eta K≤(colors b h).card*S.w e*(u.C e c).mass
  have hr : Batch.Reports K (colors b h) S u H := fun _ => mem_filter
  have hs : H ⊆ S.live := filter_subset .. 
  obtain ⟨hl,ht⟩ := Forest.P.result (hx.records hb hp hr)
    (card_image_le.trans ((card_le_card hs).trans hm))
  refine ⟨H,hr,hx.decode hs hl,ht.trans ?_⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right card_image_le _)) _

end
end WM.Desk
