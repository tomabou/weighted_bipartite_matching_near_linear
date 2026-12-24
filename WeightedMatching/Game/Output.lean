import WeightedMatching.Game.Remove

namespace WM.Route.Game
open Finset Trie Cut

def phase (x : Env) (w : List ℕ) (v : Certificate) : Phase :=
  (difference (bits x) w v.1,unique (bits x) id v.2,1)

def result (x : Env) (w u : List ℕ) (a : Arena) (o : Verdict) : Proposal :=
  o.elim (fun v => .inr (phase x w v))
    (fun d => .inl (u++lighter (bits x) (nodes a) d))

abbrev Tester := Room → Verdict

def peel (H : Tester) (y : Survey) (u : List ℕ) : Proposal :=
  if decide (y.2.1.length ≤ 4*u.length) then .inl u else
    let a := place y.1 y.2.1 y.2.2 u
    result y.1 y.2.1 u a (H (y.1,a))

def sweep (H : Tester) (y : Survey) (p : Proposal) :=
  p.elim (peel H y) Sum.inr

def replyTo (x : Env) (w : List ℕ) (p : Proposal) : Proposal :=
  p.elim (fun u => .inl (lighter (bits x) w u)) Sum.inr

def survey (H : Tester) (y : Survey) : Proposal :=
  replyTo y.1 y.2.1 ((sweep H y)^[attempts y.1] (.inl []))

def Sound (x : Env) (w : List ℕ) (g : Links) (i : ℕ) (p : Proposal) :=
  p.elim (Removed x w g i) (fun t => Stage w.toFinset g (rate x) (rate x) t ∧ t.2.2 = 1)

variable {x : Env} {w u : List ℕ} {i j : ℕ} {g : Links} {v : Certificate}
  {o : Verdict} {p : Proposal}

theorem Removed.size_core (h : Removed x w g j u) (hw : InputOK x w g)
    (hf : 4*u.length < w.length) (hv : Win x (place x w g u) v) :
    2*w.length ≤ 3*v.1.length ∧ 24*rate x*v.2.length ≤ w.length := by
  constructor
  · have := hv.many; have := h.left hw; omega
  · have he : v.2.length ≤ 2*rounds x*(2*tolerance x w) := hv.few.2
    have := Nat.mul_le_mul_left (24*rate x) he
    have ht := hw.le
    unfold attempts at ht; ring_nf at *; omega

theorem Removed.stage (h : Removed x w g j u) (hw : InputOK x w g)
    (hf : 4*u.length < w.length) (hv : Win x (place x w g u) v) :
    Stage w.toFinset g (rate x) (rate x) (phase x w v) := by
  obtain ⟨ha,hb⟩ := h.size_core hw hf hv
  have hp := hw.setting.one hw.site.log
  have hc : v.1.toFinset ⊆ w.toFinset := by
    have ht : v.1.toFinset ⊆ (nodes (place x w g u)).toFinset := hv.sub
    rw [h.eq hw] at ht
    exact ht.trans sdiff_subset
  have hi : Fits (bits x) v.1 :=
    fun _ h => hw.site.fit _ (List.mem_toFinset.mp (hc (List.mem_toFinset.mpr h)))
  have hz : Bounded (bits x) id v.2 :=
    fun _ h => hi _ (List.mem_toFinset.mp (hv.few.1 (List.mem_toFinset.mpr h)))
  have ho : (phase x w v).1.toFinset = w.toFinset \ v.1.toFinset := omit_eq hw.site.fit hi
  have hn : (phase x w v).1.Nodup := hw.site.nodup.filter _
  have he : w.toFinset \ (phase x w v).1.toFinset = v.1.toFinset := by
    rw [ho,sdiff_sdiff_eq_self hc]
  have ht : (phase x w v).2.1.toFinset = v.2.toFinset := by
    ext i
    rw [List.mem_toFinset,List.mem_toFinset]
    exact mem_unique hz (fun _ _ _ _ hh => hh) _
  have hl : (phase x w v).2.1.length ≤ v.2.length := (unique_sub hz).length_le
  have hy := card_sdiff_add_card_eq_card hc
  rw [← ho,List.toFinset_card_of_nodup hn,List.toFinset_card_of_nodup hv.nodup,hw.site.card] at hy
  refine ⟨Nat.one_pos,le_rfl,hp,hn,by rw [ho]; exact sdiff_subset,
    by rw [hw.site.card]; omega,Trie.nodup hz,by rw [ht,he]; exact hv.few.1,?_,?_,?_⟩
  · have := Nat.le_mul_of_pos_left v.2.length hp
    rw [hw.site.card]; rw [mul_assoc] at hb; omega
  · change _ ≤ 1*w.toFinset.card
    rw [one_mul,hw.site.card]; exact (Nat.mul_le_mul_left _ hl).trans hb
  · intro S U hu
    dsimp only [U] at hu
    rw [he] at hu
    have hh := hv.bound S
    rw [side,min_eq_left hu,h.net_eq hw,graph_cost] at hh
    change 1*count (w.toFinset \ (phase x w v).1.toFinset) S ≤ 1*rate x*cost g S+_
    rw [one_mul,one_mul,he,ht]
    exact hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (cost_sub (restrict_sub _ _) S)) _)

theorem Removed.freeze (h : Removed x w g j u) (hf : w.length ≤ 4*u.length) :
    Removed x w g (j+1) u :=
  ⟨h.sub,h.nodup,h.size,h.sparse,by omega⟩

theorem Removed.next (h : Removed x w g j u) (hw : InputOK x w g)
    (hf : 4*u.length < w.length) (ho : TrialOK x (place x w g u) o) :
    Sound x w g (j+1) (Game.result x w u (place x w g u) o) := by
  cases o with
  | inl => exact ⟨h.stage hw hf ho,rfl⟩
  | inr => exact h.take hw hf ho

theorem init_sound (x : Env) (w : List ℕ) (g : Links) :
    Sound x w g 0 (.inl []) :=
  (show Removed x w g 0 [] from ⟨by simp,.nil,by simp,by simp [cost,cross],by simp⟩)

theorem Sound.final (h : Sound x w g (attempts x) p) (hw : InputOK x w g) :
    Prepared x w.toFinset g (replyTo x w p) := by
  cases p with
  | inl u => exact Removed.result h hw le_rfl
  | inr => exact h

end WM.Route.Game
