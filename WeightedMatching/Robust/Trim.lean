import WeightedMatching.Robust.Compress
import WeightedMatching.Robust.ChangeCode

namespace WM.Robust.Compress
open Scale Lift Expansion Trie Machine Machine.Code
noncomputable section

def order (a b : Entry) := decide (a.2 ≤ b.2)
def entries (n : ℕ) (vs : List ℕ) (p : T ℝ) := vs.map fun i => (i,price n p i)
def trim (n : ℕ) (θ : ℝ) (vs : List ℕ) (p : T ℝ) :=
  ((Sorting.sort order n (entries n vs p)).foldl (update n θ) start).2.2

variable {n : ℕ} {θ : ℝ} {vs : List ℕ} {p : T ℝ} {l : List Entry}

theorem ordered (hp : 0 ≤ θ) (hf : ∀ a ∈ l, a.1 < 2^n)
    (hc : ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a.2 = b.2)
    (hs : l.Pairwise fun a b => a.2 ≤ b.2) :
    Good n θ l (l.foldl (update n θ) start) := by
  induction l using List.reverseRecOn with
  | nil => simp [Good,start]
  | append_singleton l a ih =>
    obtain ⟨hs',_,ha⟩ := List.pairwise_append.mp hs
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact (ih (fun a h => hf _ (by simp [h])) (fun a h b k =>
      hc a (by simp [h]) b (by simp [k])) hs').step hp
      (fun b h => ha b h _ (by simp)) (hf _ (by simp))
      (fun b h => hc b (by simp [h]) a (by simp))

theorem smaller {θ a b c : ℝ} (hc : |c| ≤ θ) (h : span θ a b) : |c-b| ≤ |c-a| := by
  rcases le_total a θ with ha|ha
  · rw [le_antisymm h.2 ((min_eq_right ha).ge.trans h.1)]
  · have hb := (min_eq_left ha).ge.trans h.1
    have hd := (le_abs_self _).trans hc
    rw [abs_of_nonpos (by linarith : c-b ≤ 0),abs_of_nonpos (by linarith : c-a ≤ 0)]
    linarith [h.2]

theorem spec (hp : 0 ≤ θ) (hf : Fits n vs) (hn : vs.length ≤ 2^n) (p : T ℝ) :
    let f := price n p
    let y := price n (trim n θ vs p)
    (∀ i ∈ vs, 0 ≤ y i ∧ y i ≤ vs.length*θ) ∧
    ∀ i ∈ vs, ∀ j ∈ vs, ∀ c : ℝ, |c| ≤ θ → |c-(y i-y j)| ≤ |c-(f i-f j)| := by
  obtain ⟨h,hs⟩ := Sorting.spec order (Sorting.byKey Prod.snd)
    (show (entries n vs p).length ≤ 2^n by simpa [entries])
  let l := Sorting.sort order n (entries n vs p)
  have he : ∀ a ∈ l, a.1 ∈ vs ∧ a.2 = price n p a.1 := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (h.mem_iff.mp ha)
    exact ⟨hb,rfl⟩
  have hi : ∀ i ∈ vs, (i,price n p i) ∈ l :=
    fun i hx => h.mem_iff.mpr (List.mem_map.mpr ⟨i,hx,rfl⟩)
  have hg := ordered (n := n) (l := l) hp (fun a ha => hf _ (he a ha).1)
    (fun a ha b hb e => by rw [(he _ ha).2,(he _ hb).2,e])
    (by simpa only [order,decide_eq_true_eq] using hs)
  constructor
  · intro i hx
    have hh := hg.2.2.2.2.1 _ (hi i hx)
    have ht := hg.2.2.1.2
    rw [show l.length = vs.length from h.length_eq.trans (List.length_map _)] at ht
    exact ⟨hh.1,hh.2.1.trans ht⟩
  · intro i hv j hw c hc
    rcases le_total (price n p j) (price n p i) with h'|h'
    · exact smaller hc (hg.2.2.2.2.2 _ (hi i hv) _ (hi j hw) h')
    · have hh := smaller (c := -c) (by rwa [abs_neg]) (hg.2.2.2.2.2 _ (hi j hw) _ (hi i hv) h')
      rw [show ∀ a b : ℝ, -c - (a-b) = -(c-(b-a)) from fun a b => by ring,
          show ∀ a b : ℝ, -c - (a-b) = -(c-(b-a)) from fun a b => by ring,
          abs_neg,abs_neg] at hh
      exact hh

theorem common {ι : Type} {G : Net ι ℕ} {u : Vec ι} {A k t : ℝ}
    (hp : 0 ≤ θ) (hf : Fits n vs) (hn : vs.length ≤ 2^n)
    (hc : Closed G vs.toFinset) (hb : ∀ e ∈ G.E, |G.c e| ≤ θ)
    (hu : ∀ e ∈ G.E, 0 ≤ u e) (ht : 0 < t) (h : Common G u A k t (price n p)) :
    Common G u A k t (price n (trim n θ vs p)) := by
  apply compressed h ht hu
  intro e he
  obtain ⟨hv,hw⟩ := hc _ he
  exact (spec hp hf hn p).2 _ (List.mem_toFinset.mp hv) _ (List.mem_toFinset.mp hw) _ (hb _ he)

end
end WM.Robust.Compress
