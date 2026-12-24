import Near.Measure
import Near.Tags
import Near.Peel

/-!
Use the weighted reduction first on the input and then on the independent
objective restricted to the survivors. The second graph is feasible even
though no member of its perfect matching family has yet been computed.
-/
namespace WM.Near
open Machine Machine.Code
noncomputable section

def auxFee (L : ℕ) :=
  labelFee L (2^L) + Peel.bill L (2^L) + restoreFee L (2^L) (2^L) + 500*2^L + 800
def relabel (L : ℕ) (i : Input ℝ) : Input ℝ := (i.1,tags L i.2)
def extract (f : Solver) (x : ℕ × Input ℝ) :=
  let T := f (relabel x.1 x.2)
  restore x.1 (Peel.solve x.1 T) x.2.2
def two (f : Solver) (i : Input ℝ) :=
  extract f (level i,i.1,f i)

namespace P
variable {f : Solver}

def relabel : Code ℝ (fun x : ℕ × Input ℝ => Near.relabel x.1 x.2) :=
  arg.snd.fst.pair ((arg.fst.pair arg.snd.snd).seq tags)
def extract (a : Code ℝ f) : Code ℝ (Near.extract f) :=
  (arg.fst.pair (((arg.fst.pair (relabel.seq a)).seq Peel.P.solve).pair arg.snd.snd)).seq restore
def two (a : Code ℝ f) : Code ℝ (Near.two f) :=
  (level.pair (arg.fst.pair a)).seq (extract a)

theorem two_time (a : Code ℝ f) (i : Input ℝ) :
    let L := Near.level i
    let j := Near.relabel L (i.1,f i)
    let u := Peel.solve L (f j)
    (two a).time i ≤ a.time i + a.time j + level.time i +
      tags.time (L,f i) + Peel.P.solve.time (L,f j) + restore.time (L,u,f i) + 110 := by
  unfold two extract relabel
  scalar_time
  unfold Near.relabel; omega
end P

theorem auxFee_le {L s a b : ℕ} (hs : s ≤ 2^L) (ha : a ≤ 2^L) (hb : b ≤ 2^L) :
    290*2^L+310 + labelFee L s + Peel.bill L a + restoreFee L b s + 110 ≤ auxFee L := by
  have h₁ : labelFee L s ≤ labelFee L (2^L) := by unfold labelFee; gcongr
  have h₂ : Peel.bill L a ≤ Peel.bill L (2^L) := by unfold Peel.bill; gcongr
  have h₃ : restoreFee L b s ≤ restoreFee L (2^L) (2^L) := by unfold restoreFee; gcongr
  unfold auxFee
  omega

theorem two_spec {p C B : ℕ} {f : Solver} {a : Code ℝ f} (h : Reduces a p C)
    (hb : ∀ G : Instance ℝ, (∃ m, Perfect G m) → Cost p B G.m (auxFee (level G.input))) :
    Minimizes (P.two a) p (2^p*(2^p*(C+C)+B)) := by
  intro G hs hp
  let L := level G.input
  have hg : G.m+G.n ≤ 2^L := (parameters hp).1
  obtain ⟨hr,ht⟩ := h G hs hp
  let S := G.restrict hr.sub
  obtain ⟨_,⟨m,hm⟩,_⟩ := Scale.common_price hp
  have hs' : Simple S := hs.sublist (hr.sub.map _)
  have hf : ∃ m, Perfect S m := ⟨m,hr.witness hm⟩
  have h₁ : S.m ≤ G.m := hr.sub.length_le
  have h₂ : S.m ≤ 2^L := by omega
  have h₃ : S.l ≤ 2^L := (show S.l ≤ G.n from Nat.le_add_right _ _).trans (by omega)
  have h₄ : S.r ≤ 2^L := (show S.r ≤ G.n from Nat.le_add_left _ _).trans (by omega)
  let H := tagged S L
  have hh : Sync S H := sync h₂
  have ho : ∃ m, Perfect H m := hh.feasible hs' h₃ hf
  obtain ⟨hsur,hcost⟩ := h H (hh.simple hs') ho
  obtain ⟨u,hu,ha⟩ := (priced S L).alone ho hsur
  let T := f H.input
  have hlu : Trie.Bounded L src T := fun e he =>
    (H.bounds e (hsur.sub.subset he)).1.trans_le h₃
  have hlv : Trie.Bounded L dst T := fun e he =>
    (H.bounds e (hsur.sub.subset he)).2.trans_le h₄
  obtain ⟨hperm,htime⟩ := Peel.spec hlu hlv ha
  refine ⟨hr.cheapest (restore_perfect hh hs' h₃ hu hperm),?_⟩
  have hra : H.m ≤ G.m := hh.size ▸ h₁
  have hc := (ht.add (hcost.increase hra)).add (hb G hp)
  apply hc.mono
  apply (P.two_time a G.input).trans
  have ht' : T.length ≤ 2^L := hsur.sub.length_le.trans (by rw [← show H.m=H.edges.length from rfl,← hh.size]; exact h₂)
  have hz : (Peel.solve L T).length ≤ 2^L := by
    rw [hperm.length_eq,List.length_map]
    exact ha.toMatching.length_le_edges.trans ht'
  have hz' := auxFee_le h₂ ht' hz
  have hlevel : P.level.time G.input ≤ 290*2^L+310 :=
    (P.level_time _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 290 hg) _)
  have htag := P.tags_time L S.edges
  have hrest := P.restore_time L (Peel.solve L T) S.edges
  change a.time G.input + a.time H.input + P.level.time G.input +
    P.tags.time (L,S.edges) + Peel.P.solve.time (L,T) +
    P.restore.time (L,Peel.solve L T,S.edges) + 110 ≤
    a.time G.input + a.time H.input + auxFee L
  change 290*2^L+310 + labelFee L S.edges.length + Peel.bill L T.length +
    restoreFee L (Peel.solve L T).length S.edges.length + 110 ≤ auxFee L at hz'
  omega

end
end WM.Near
