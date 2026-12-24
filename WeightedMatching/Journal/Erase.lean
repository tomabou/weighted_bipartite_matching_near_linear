import WeightedMatching.Journal.Write
namespace WM.Route.Journal
open Repair Trie Finset

def destroyed (l : Paths) (e : Edge) := l.filter fun p => uses e p.2
def remain (l : Paths) (e : Edge) := l.filter fun p => !uses e p.2
def read (n : ℕ) (j : Log) (e : Edge) := unique n Prod.fst (active n j e)
def burn (n : ℕ) (t : T Bool) (u : List Tag) :=
  u.foldl (fun v a => put n v (a.1,true)) t
def cancel (n : ℕ) (j : Log) (u : List Tag) : Log := ((j.1.1,burn n j.1.2 u),j.2)
def pay (u : List Tag) : Source := u.map (fun a => a.2.1) ++ u.map (fun a => a.2.2)
def withdraw (n : ℕ) (j : Log) (e : Edge) :=
  let u := read n j e
  (cancel n j u,pay u)

variable {n c a i : ℕ} {E : Edges} {e f : Edge} {j : Log} {l : Paths}
  {t : Tag} {p : PathId} {s : Shipment} {y : Walks} {u : List Tag}

theorem paths_remain (l : Paths) (e : Edge) :
    paths (remain l e) = survivors e (paths l) := by
  rw [survivors,paths,paths,List.filter_map]; rfl
theorem paths_destroyed (l : Paths) (e : Edge) :
    paths (destroyed l e) = doomed e (paths l) := by
  rw [doomed,paths,paths,List.filter_map]; rfl

theorem burn_iff (t : T Bool) (hu : Bounded n Prod.fst u) (hi : i < 2^n) :
    get n (burn n t u) i = none ↔ get n t i = none ∧ i ∉ u.map Prod.fst := by
  induction u generalizing t with
  | nil => simp [burn]
  | cons a u ih =>
    rw [burn,List.foldl_cons,← burn,ih _ (fun _ hm => hu _ (List.mem_cons_of_mem _ hm)),
      put,get_set _ _ _ (hu a List.mem_cons_self) hi]
    by_cases he : i = a.1 <;> simp [he]

theorem Valid.read_perm (h : Valid n E c j l) (hn : j.1.1 ≤ 2^n) (he : e ∈ E) :
    (read n j e).Perm ((destroyed l e).map stamp) := by
  have hf := h.active_bounded hn he
  apply List.perm_of_nodup_nodup_toFinset_eq (Trie.nodup hf)
  · apply List.Nodup.of_map Prod.fst
    rw [List.map_map]; exact ((List.filter_sublist (p := fun p : PathId => uses e p.2)).map
      Prod.fst).nodup h.keys
  · ext t
    rw [List.mem_toFinset,List.mem_toFinset,mem_unique hf (h.active_keyed he),
      h.ref _ he t,List.mem_map]
    simp only [Uses,destroyed,List.mem_filter,and_assoc]

theorem Valid.paid (h : Valid n E c j l) (hn : j.1.1 ≤ 2^n) (he : e ∈ E) :
    (withdraw n j e).2.Perm (Transfer.ends (doomed e (paths l))) ∧
    (withdraw n j e).2.length ≤ 2*c := by
  have hp := h.read_perm hn he
  constructor
  · rw [← paths_destroyed,withdraw,pay,Transfer.ends,paths]
    exact (hp.map _).append (hp.map _) |>.trans (by simp [List.map_map,stamp,Function.comp_def])
  · have hh : (read n j e).length ≤ c := (unique_sub (h.active_bounded hn he)).length_le.trans
      ((List.length_filter_le _ _).trans (h.size _ he))
    simp only [withdraw,pay,List.length_append,List.length_map]; omega

theorem fresh_iff (n : ℕ) (j : Log) (t : Tag) : fresh n j t ↔ get n j.1.2 t.1 = none := by
  unfold fresh; cases get n j.1.2 t.1 <;> simp

theorem Valid.live_after (h : Valid n E c j l) (hn : j.1.1 ≤ 2^n) (he : e ∈ E)
    (hp : p ∈ l) :
    fresh n (withdraw n j e).1 (stamp p) ↔ ¬uses e p.2 := by
  have hf := h.active_bounded hn he
  have hb : Bounded n Prod.fst (read n j e) := fun _ ha => hf _ ((unique_sub hf).subset ha)
  rw [fresh_iff]
  change get n (burn n j.1.2 (read n j e)) p.1 = none ↔ _
  have hm : get n j.1.2 p.1 = none := (fresh_iff _ _ _).mp (h.live _ hp).2
  rw [burn_iff _ hb ((h.live _ hp).1.trans_le hn),hm,eq_self,true_and]
  rw [(h.read_perm hn he |>.map Prod.fst).mem_iff]
  apply not_congr
  rw [List.map_map,List.mem_map]
  constructor
  · rintro ⟨q,hq,hq'⟩
    obtain ⟨hh,hu⟩ := List.mem_filter.mp hq
    rw [← stamp_inj h hh hp hq']; exact hu
  · exact fun hu => ⟨p,List.mem_filter.mpr ⟨hp,hu⟩,rfl⟩

theorem Valid.withdraw (h : Valid n E c j l) (hn : j.1.1 ≤ 2^n) (he : e ∈ E) :
    Valid n (E.erase e) c (Journal.withdraw n j e).1 (remain l e) := by
  have hf := h.active_bounded hn he
  have hb : Bounded n Prod.fst (read n j e) := fun _ ha => hf _ ((unique_sub hf).subset ha)
  refine ⟨(List.filter_sublist.map Prod.fst).nodup h.keys,?_,?_,
    fun _ hm => h.size _ (mem_erase.mp hm).2,fun _ hm => h.small _ (mem_erase.mp hm).2,?_⟩
  · intro p hp
    obtain ⟨ha,hu⟩ := List.mem_filter.mp hp
    exact ⟨(h.live _ ha).1,(h.live_after hn he ha).mpr (by simpa using hu)⟩
  · intro i hi hi'
    apply (burn_iff _ hb hi').mpr
    refine ⟨h.future i hi hi',?_⟩
    intro hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact (h.small _ he _ (List.mem_filter.mp ((unique_sub hf).subset ha)).1).not_ge hi
  · intro f hm t
    have hF := (mem_erase.mp hm).2
    constructor
    · intro ht
      obtain ⟨hr,ht'⟩ := List.mem_filter.mp ht
      have ho : fresh n j t :=
        (fresh_iff _ _ _).mpr (((burn_iff _ hb ((h.small _ hF _ hr).trans_le hn)).mp
          ((fresh_iff _ _ _).mp ht')).1)
      obtain ⟨a,ha,hu,rfl⟩ := (h.ref _ hF t).mp (List.mem_filter.mpr ⟨hr,ho⟩)
      exact ⟨a,List.mem_filter.mpr ⟨ha,by simpa using (h.live_after hn he ha).mp ht'⟩,hu,rfl⟩
    · rintro ⟨a,ha,hu,rfl⟩
      obtain ⟨hr,hx⟩ := List.mem_filter.mp ha
      have ht := (h.ref _ hF _).mpr ⟨a,hr,hu,rfl⟩
      exact List.mem_filter.mpr ⟨(List.mem_filter.mp ht).1,
        (h.live_after hn he hr).mpr (by simpa using hx)⟩

end WM.Route.Journal
