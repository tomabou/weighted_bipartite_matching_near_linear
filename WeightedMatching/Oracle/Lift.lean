import WeightedMatching.Oracle.Selection
namespace WM.Oracle
open Scale Lift Tree
open Atlas (Chart Picture net)
open Layer (SetE Arc)
open Priority (Bid Queue)
open Node (denom numerator)
open Flow (gain)
noncomputable section

def Asked (E : SetE) (n : ℕ) (g : Save.Gains) := Represented Atlas.ends E (gain n g)
structure Reply (E : SetE) (n : ℕ) (g : Save.Gains) (k : ℝ) (q : Q) (s : Answer) : Prop where
  oracle : (net E).Oracle (gain n g) k q
  value : s=label (gain n g) q s.2.2.2

structure Model (C : Chart) (F : SetE) (b : Vec ℕ) (r χ A : ℝ) : Prop where
  sound : C.Sound
  marked : C.Marked F
  keys : Atlas.Keyed F
  valid : (C.diagram F b r).Valid χ A

variable {C : Chart} {F : SetE} {b : Vec ℕ} {r χ A k : ℝ} {v : ℕ} {a : Bid} {q : Q}
  {s : Answer} {g : Save.Gains} {t : Queue} {o : Option Bid}
theorem beaten_bound (h : C.Sound) (F : SetE) (b : Vec ℕ) (r : ℝ) {x j : ℝ}
    (hb : beaten C x j) : ∀ u ∈ C.nodes, 0<(C.diagram F b r).J u →
      j * |gain C.n C.a.g ((C.diagram F b r).localDir u)| ≤ x * (C.diagram F b r).J u := by
  intro u hu hp
  rw [Flow.denom_eq h] at hp
  rw [Flow.local_gain h F b r hu,Flow.denom_eq h,mul_comm j]
  exact hb u hu hp

theorem local_value (h : C.Sound) (F : SetE) (b : Vec ℕ) (r : ℝ)
    (hg : Asked (C.a.H ∪ F) C.n C.a.g) (hu : a.1 ∈ C.nodes) (he : a=Priority.bid C a.1) :
    gain C.n C.a.g (orient a ((C.diagram F b r).localDir a.1))=|a.2.1| := by
  have hh : a.2.1=numerator (C.packet a.1) := congrArg (fun x : Bid => x.2.1) he
  have hr : Represented (net (C.a.H ∪ F)).D (net (C.a.H ∪ F)).E (gain C.n C.a.g) := hg
  rw [orient]
  split
  · next hp => rw [Flow.local_gain h F b r hu,← hh,abs_of_nonneg hp]
  · next hn => rw [Net.gain_neg hr,Flow.local_gain h F b r hu,← hh,abs_of_neg (lt_of_not_ge hn)]

namespace Model
variable (m : Model C F b r χ A)
include m

theorem request (hg : Asked (C.a.H ∪ F) C.n C.a.g) (hc : Flow.Carries C g) :
    Asked (C.children F b) (Atlas.next C.n) g := by
  rw [Asked,hc.eq m.sound F b r,← Chart.list_eq m.marked b r]
  exact Atlas.represent m.keys (m.valid.represented hg)

theorem child (hc : Flow.Carries C g) (h : Reply (C.children F b) (Atlas.next C.n) g k q s) :
    (C.diagram F b r).child.Oracle ((C.diagram F b r).transpose (gain C.n C.a.g)) k q ∧
    s=label ((C.diagram F b r).transpose (gain C.n C.a.g)) q s.2.2.2 := by
  obtain ⟨ht,he⟩ := h; rw [hc.eq m.sound F b r] at ht he
  rw [← Chart.list_eq m.marked b r] at ht
  exact ⟨Atlas.lift_oracle m.keys ht,he⟩

theorem lift (hk : 0≤k) (hg : Asked (C.a.H ∪ F) C.n C.a.g)
    (ht : (C.diagram F b r).child.Oracle ((C.diagram F b r).transpose (gain C.n C.a.g)) k q)
    (hs : s=label ((C.diagram F b r).transpose (gain C.n C.a.g)) q s.2.2.2)
    (ho : Selected C s o) (i : ℕ) :
    Reply (C.a.H ∪ F) C.n C.a.g (Diagram.loss χ A k) (result (C.diagram F b r) q o) (answer i r s o) := by
  rw [hs] at ho ⊢
  cases o with
  | none =>
    refine ⟨m.valid.oracle hk hg ht ht.cut.pos ht.cut.nonneg
      ((m.valid.lift_tv q.d).trans ht.cut.upper) (beaten_bound m.sound F b r ho) ?_,rfl⟩
    exact (mul_comm q.J _).le
  | some a =>
    obtain ⟨hu,ha,hp,hb,hs'⟩ := ho
    have hv := local_value m.sound F b r hg hu ha
    have hd : (C.diagram F b r).J a.1=a.2.2 :=
      (Flow.denom_eq m.sound _ _ _ _).trans (congrArg (fun x : Bid => x.2.2) ha).symm
    have hl : (net (C.a.H ∪ F)).tv (orient a ((C.diagram F b r).localDir a.1)) ≤ a.2.2 := by
      rw [orient]; split
      · exact (m.valid.local_tv hu).trans_eq hd
      · rw [Net.tv_neg]; exact (m.valid.local_tv hu).trans_eq hd
    refine ⟨m.valid.oracle (d:=orient a ((C.diagram F b r).localDir a.1)) (j:=a.2.2) hk hg ht hp (by rw [hv]; exact abs_nonneg _) hl ?_ ?_,?_⟩
    · rw [hv]; exact beaten_bound m.sound F b r hb
    · rw [hv,mul_comm a.2.2]; exact hs'
    · simp only [answer,label,result,direction,Option.elim,hv]; rfl

theorem solve (hk : 0≤k) (hg : Asked (C.a.H ∪ F) C.n C.a.g)
    (hc : Flow.Carries C g) (hv : Priority.Valid C t)
    (h : Reply (C.children F b) (Atlas.next C.n) g k q s) (i : ℕ) :
    Reply (C.a.H ∪ F) C.n C.a.g (Diagram.loss χ A k)
      (result (C.diagram F b r) q (pick t s)) (answer i r s (pick t s)) := by
  obtain ⟨ht,he⟩ := m.child hc h
  exact m.lift hk hg ht he (selected hv (by rw [he]; exact ht.cut.pos)) i
end Model
end
end WM.Oracle
