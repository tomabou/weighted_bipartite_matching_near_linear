import WeightedMatching.Route.Programs

namespace WM.Route.P
open Machine Machine.Code Trie
noncomputable section

theorem init_time (a : Input) : init.time a ≤ 29 := by unfold init; scalar_time; omega

theorem where_time (x : Settings) (s : State) (a : Token) :
    whereAt.time ((x,s),a) ≤ 51 := by
  have := active_time a.1 (Route.stack s)
  unfold whereAt; scalar_time; omega

theorem useSlot_time (x : Settings) (s : State) (v : ℕ) :
    useSlot.time ((x,s),v) ≤ 382*bits x+220 := by
  have := write_time x (Route.room s) v (Route.slots x (Route.room s) v).tail
  have := slots_time x (Route.room s) v
  unfold useSlot room; scalar_time
  unfold Route.room at *; omega

theorem applyFlow_time (x : Settings) (s : State) :
    applyFlow.time (x,s) ≤ (382*bits x+267)*(Route.stack s).length+49 := by
  have := pour_time x (Route.flow s) (Route.stack s)
  unfold applyFlow stack flow; scalar_time
  unfold Route.flow Route.stack at *; omega

theorem success_time (x : Settings) (s : State) (a : Token) (i j : ℕ) :
    success.time ((((x,s),a),i),j) ≤
      (382*bits x+267)*(Route.stack s).length+382*bits x+430 := by
  have := useSlot_time x s i
  have := applyFlow_time x s
  unfold success rows stack sent todo; scalar_time; omega

theorem fail_time (x : WithToken) : fail.time x ≤ 95 := by
  unfold fail sent lost journal todo; scalar_time; omega

theorem climb_time (x : Settings) (s : State) (i : ℕ) :
    climb.time ((x,s),i) ≤ 684*bits x+500 := by
  have := raise_time x (Route.rows s) i
  unfold climb rows sent lost journal stack todo; scalar_time
  unfold Route.rows at *; omega

theorem discard_time (x : Settings) (s : State) (i : ℕ) :
    discard.time ((x,s),i) ≤ 533*bits x+355 := by
  have := skip_time x (Route.rows s) i
  unfold discard rows; scalar_time
  unfold Route.rows at *; omega

theorem push_time (x : Selected) : push.time x ≤ 75 := by
  unfold push todo stack; scalar_time; omega

theorem heightAt_time (x : Settings) (s : State) (i : ℕ) :
    heightAt.time ((x,s),i) ≤ 302*bits x+174 := by
  have := ht_time x (Route.rows s) i
  unfold heightAt rows; scalar_time
  unfold Route.rows at *; omega

theorem enter_time (x : Settings) (s : State) (i : ℕ) (d : Dart) :
    enter.time (((x,s),i),d) ≤ 906*bits x+750 := by
  have := live_time x d
  have := avail_time x (Route.flow s) d
  have := heightAt_time x s i
  have := head_time d
  have := heightAt_time x s (Route.head d)
  unfold enter flow; scalar_time
  unfold Route.flow at *; omega

theorem examine_time (x : Settings) (s : State) (i : ℕ) :
    examine.time ((x,s),i) ≤ 1741*bits x+1310 := by
  have := climb_time x s i
  have := cell_time x (Route.rows s) i
  have := discard_time x s i
  unfold examine rows; scalar_time
  unfold Route.rows at *
  cases (Route.cell x s.1.1 i).2.head? with
  | none => simp only [Option.elim_none]; omega
  | some d =>
    have := enter_time x s i d
    have := push_time (((x,s),i),d)
    simp only [Option.elim_some]; split <;> omega

theorem guard_time (x : Settings) (s : State) (a : Token) :
    guard.time ((x,s),a) ≤ 302*bits x+210 := by
  have := heightAt_time x s a.1
  unfold guard; scalar_time; omega

end
end WM.Route.P
