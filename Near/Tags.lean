import Near.Separation
import Near.Sieve
import Near.Restore
import WeightedMatching.Scale.Bipartite
import WeightedMatching.Game.Peak

/-! A second, independent objective on the reduced graph. The new
identifier of an edge is its prime. It is used only on this invocation. -/
namespace WM.Near
open Primes Machine Machine.Code
noncomputable section

def tag (x : EdgeR × Label) : EdgeR :=
  (x.2.1,src x.1,dst x.1,1/x.2.2)
def tags (L : ℕ) (l : EList) := (l.zip (primes L)).map tag

variable {G : Instance ℝ} {L : ℕ} {l m : EList}

theorem tags_numbered (L : ℕ) (l : EList) : ((tags L l).map number).Nodup := by
  have hh : (l.zip (primes L)).map Prod.snd =
      (primes L).take (min l.length (primes L).length) := by
    rw [List.zip_eq_zip_take_min]
    exact List.map_snd_zip (by simp [List.length_take])
  rw [tags,List.map_map]
  change ((l.zip (primes L)).map (Prod.fst ∘ Prod.snd)).Nodup
  rw [← List.map_map,hh]
  exact (distinct L).sublist ((List.take_sublist _ _).map _)

theorem tags_ends (h : l.length ≤ 2^L) : (tags L l).map ends = l.map ends := by
  rw [tags,List.map_map]
  change ((l.zip (primes L)).map (ends ∘ Prod.fst)) = _
  rw [← List.map_map,List.map_fst_zip (h.trans (many L))]

def tagged (G : Instance ℝ) (L : ℕ) : Instance ℝ where
  l := G.l
  r := G.r
  edges := tags L G.edges
  numbered := tags_numbered _ _
  bounds e he := by
    obtain ⟨⟨a,p⟩,ha,rfl⟩ := List.mem_map.mp he
    exact G.bounds a (List.of_mem_zip ha).1

theorem sync (h : G.m ≤ 2^L) : Sync G (tagged G L) :=
  ⟨rfl,rfl,(tags_ends h).symm⟩

def Priced (G : Instance ℝ) :=
  ∀ e ∈ G.edges, (number e).Prime ∧ wt e = price (number e)

theorem priced (G : Instance ℝ) (L : ℕ) : Priced (tagged G L) := by
  intro e he
  obtain ⟨⟨a,p⟩,ha,rfl⟩ := List.mem_map.mp he
  obtain ⟨_,hp,he⟩ := (primes_mem _ p).mp (List.of_mem_zip ha).2
  exact ⟨hp,show 1/p.2 = 1/(p.1:ℝ) by rw [he]⟩

theorem Priced.total (h : Priced G) (hm : m ⊆ G.edges) :
    WM.total wt m = Primes.sum (m.map number) := by
  rw [WM.total,Primes.sum,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun e he => (h e (hm he)).2)

theorem Priced.valid (h : Priced G) (hm : m ⊆ G.edges) :
    ∀ p ∈ m.map number, Nat.Prime p := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  exact (h a (hm ha)).1

theorem Priced.unique (h : Priced G) (hm : Cheapest G m) (hl : Cheapest G l) :
    l ⊆ m := by
  have hh := le_antisymm (hl.2 m hm.1) (hm.2 l hl.1)
  rw [h.total hl.1.sub,h.total hm.1.sub] at hh
  have hs := subset_of_sum (h.valid hl.1.sub) (h.valid hm.1.sub) hl.1.toMatching.numbered hh
  intro e he
  obtain ⟨a,ha,heq⟩ := List.mem_map.mp (hs (List.mem_map_of_mem he))
  exact List.inj_on_of_nodup_map G.numbered (hm.1.sub ha) (hl.1.sub he) heq ▸ ha

theorem Priced.alone (h : Priced G) (hp : ∃ m, Perfect G m) (hr : Reduced G l) :
    ∃ m, Perfect G m ∧ Peel.Alone l m := by
  obtain ⟨_,⟨m,hm⟩,_⟩ := Scale.common_price hp
  refine ⟨m,hm.1,⟨⟨hr.keep m hm,hm.1.left,hm.1.right⟩,G.nodup.sublist hr.sub,
    fun e he => hm.1.coverL _ (G.bounds e (hr.sub.subset he)).1,
    fun e he => hm.1.coverR _ (G.bounds e (hr.sub.subset he)).2,?_⟩⟩
  intro r h' he
  have hf : Matching G.edges r := ⟨h'.sub.trans hr.sub.subset,h'.left,h'.right⟩
  have hpr : Perfect G r := hf.perfect_iff.mpr (by rw [he]; exact hm.1.toMatching.perfect_iff.mp hm.1)
  exact h.unique hm (hr.done r hpr h'.sub)

def labelFee (L s : ℕ) := Primes.bill (width L) (limit L) + 250*(L+s+1)
namespace P
def limit : Code ℝ Primes.limit :=
  (nat 2).binary (((nat 4).binary (arg.binary (atom .oneI) .plusI) .mulI).binary
    Route.Game.P.width .mulI) .mulI
def width : Code ℝ Primes.width :=
  ((nat 2).binary arg .mulI).binary (nat 4) .plusI
def primes : Code ℝ Primes.primes := (width.pair limit).seq Primes.P.sieve

def tag : Code ℝ Near.tag :=
  arg.snd.fst.pair (arg.fst.snd.fst.pair (arg.fst.snd.snd.fst.pair
    ((atom .one).binary arg.snd.snd (.quotient div_zero))))
def tags : Code ℝ (fun x : ℕ × EList => Near.tags x.1 x.2) :=
  ((arg.snd.pair (arg.fst.seq primes)).seq zip).map (arg.snd.seq tag)

theorem primes_time (L : ℕ) :
    primes.time L ≤ Primes.bill (Primes.width L) (Primes.limit L)+22*L+120 := by
  have := Route.Game.P.width_time L
  have := Primes.P.sieve_time (limit_lt L)
  unfold primes limit width; scalar_time; simp only [nat_time]; omega

theorem tags_time (L : ℕ) (l : EList) : tags.time (L,l) ≤ labelFee L l.length := by
  have := primes_time L
  have := zip_time (W:=ℝ) l (Primes.primes L)
  unfold tags labelFee
  apply le_trans (map_le _ _ _ 90 ?_)
  · scalar_time; rw [List.length_zip]; omega
  · intros; unfold tag; scalar_time; omega

end P
end
end WM.Near
