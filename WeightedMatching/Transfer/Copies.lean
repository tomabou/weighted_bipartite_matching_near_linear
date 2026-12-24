import WeightedMatching.Game.Theorem
import WeightedMatching.Cut.Repair

/-! Numbered copies for the high-level routing step. Copies with the
same owner retain different identities throughout all bisections. -/
namespace WM.Route.Transfer
open Trie Cut Finset
open Game (Site Split)

abbrev Book := ℕ × T ℕ
abbrev Roll := Book × List ℕ
def owner (d : Book) (i : ℕ) := lookup d.1 d.2 i 0
def token (d : Book) (i : ℕ) : Token := (owner d i,i)
def assign (d : Book) (l : List ℕ) := l.map (token d)
def rep (n : ℕ) (w : T ℕ) (v : ℕ) := 2*lookup n w v 1
def raw (n : ℕ) (w : T ℕ) (u : List ℕ) := u.flatMap fun v => List.replicate (rep n w v) v
def record (n : ℕ) (l : List ℕ) : Roll :=
  ((n,table n ((List.range l.length).zip l)),List.range l.length)
def copies (n : ℕ) (w : T ℕ) (u : List ℕ) := record n (raw n w u)
def sheet (r : Roll) := assign r.1 r.2

structure Roster (V : Verts) (m : Mass) (n k : ℕ) (r : Roll) : Prop where
  book : r.1.1 = n
  proper : Site n k r.2
  sub : Within V (sheet r)
  times : ∀ v ∈ V, freq (sheet r) v = 2*m v
  size : r.2.length = 2*volume m V

variable {n k i : ℕ} {w : T ℕ} {u l : List ℕ} {m : Mass} {V : Verts} {r : Roll}
  {p : Greedy.Pair}

theorem raw_count (n : ℕ) (w : T ℕ) (u : List ℕ) (v : ℕ) :
    (raw n w u).count v = u.count v * rep n w v := by
  induction u with
  | nil => simp [raw]
  | cons a u ih =>
    rw [raw,List.flatMap_cons,List.count_append,← raw,ih,List.count_cons]
    by_cases ha : a = v
    · subst a; simp [add_mul,add_comm]
    · have hh : v ∉ List.replicate (rep n w a) a := by simp [Ne.symm ha]
      simp [ha,List.count_eq_zero_of_not_mem hh]

theorem raw_length (n : ℕ) (w : T ℕ) (u : List ℕ) :
    (raw n w u).length = (u.map (rep n w)).sum := by
  rw [raw,List.flatMap_def,List.length_flatten,List.map_map]
  simp [Function.comp_def]

theorem raw_size (hn : u.Nodup) (hw : ∀ v ∈ u.toFinset, lookup n w v 1 = m v) :
    (raw n w u).length = 2*volume m u.toFinset := by
  rw [raw_length,← List.sum_toFinset _ hn,volume,mul_sum]
  exact sum_congr rfl fun v hv => by rw [rep,hw v hv]

theorem record_eq (h : l.length ≤ 2^n) :
    (sheet (record n l)).map Prod.fst = l := by
  let t := (List.range l.length).zip l
  have hs : t.map Prod.fst = List.range l.length := List.map_fst_zip (by simp)
  have hh : t.map Prod.snd = l := List.map_snd_zip (by simp)
  have hf : ∀ a ∈ t, a.1 < 2^n := by
    intro a ha
    have := List.mem_map_of_mem (f := Prod.fst) ha
    rw [hs,List.mem_range] at this; omega
  have hd : (t.map Prod.fst).Nodup := by rw [hs]; exact List.nodup_range
  change ((List.range l.length).map (token (n,table n t))).map Prod.fst = l
  rw [← hs,List.map_map,List.map_map]
  apply Eq.trans _ hh
  apply List.map_congr_left
  rintro ⟨i,v⟩ hv
  have ht := table_eq hf hv (fun b hb he =>
    congrArg Prod.snd (List.inj_on_of_nodup_map hd hb hv he.symm))
  simp only [Function.comp_def,token,owner,lookup,ht,Option.getD_some]

theorem roster (hn : u.Nodup) (hw : ∀ v ∈ u.toFinset, lookup n w v 1 = m v)
    (hp : 0 < volume m u.toFinset) (hk : 2*volume m u.toFinset < 2^k)
    (hb : 2^k ≤ 2^n) (hlog : 2 ≤ k) :
    Roster u.toFinset m n k (copies n w u) := by
  have hl := raw_size hn hw
  have he := record_eq (n := n) (l := raw n w u) (by omega)
  have hs : (copies n w u).2.length = 2*volume m u.toFinset := List.length_range.trans hl
  refine ⟨rfl,⟨?_,List.nodup_range,by omega,by omega,by omega,hlog⟩,?_,?_,hs⟩
  · intro i hi
    have := List.mem_range.mp (show i ∈ List.range (raw n w u).length from hi); omega
  · intro a ha
    have hm := List.mem_map_of_mem (f := Prod.fst) ha
    unfold copies at hm
    rw [he] at hm
    obtain ⟨v,hv,hh⟩ := List.mem_flatMap.mp hm
    have := (List.mem_replicate.mp hh).2
    exact List.mem_toFinset.mpr (this.symm ▸ hv)
  · intro v hv
    rw [← Greedy.count_map,copies,he,raw_count,List.count_eq_one_of_mem hn (List.mem_toFinset.mp hv),
      one_mul,rep,hw v hv]

theorem Roster.split (h : Roster V m n k r) (hs : Split r.2.toFinset p) :
    (assign r.1 p.1 ++ assign r.1 p.2).Perm (sheet r) := by
  rw [assign,assign,← List.map_append]
  exact (List.perm_of_nodup_nodup_toFinset_eq hs.nodup h.proper.nodup hs.all).map _

theorem Roster.halves (h : Roster V m n k r) (hs : Split r.2.toFinset p) :
    (assign r.1 p.1).length = volume m V ∧ (assign r.1 p.2).length = volume m V := by
  have he := hs.length
  rw [h.proper.card,h.size] at he
  have := hs.same
  simp only [assign,List.length_map]; omega

theorem Roster.bounds (h : Roster V m n k r) (hs : Split r.2.toFinset p) :
    Within V (assign r.1 p.1) ∧ Within V (assign r.1 p.2) ∧
    Dominated V m 2 (freq (assign r.1 p.1)) ∧ Dominated V m 2 (freq (assign r.1 p.2)) := by
  have hp := h.split hs
  have hh := fun v hv => (freq_append _ _ v).symm.trans
    ((congrFun (freq_perm hp) v).trans (h.times v hv))
  exact ⟨fun _ hm => h.sub _ (hp.mem_iff.mp (List.mem_append_left _ hm)),
    fun _ hm => h.sub _ (hp.mem_iff.mp (List.mem_append_right _ hm)),
    fun v hv => by rw [← hh v hv]; omega,fun v hv => by rw [← hh v hv]; omega⟩

end WM.Route.Transfer
