import WeightedMatching.Mirror.RankCode
import WeightedMatching.Mirror.Graph
import WeightedMatching.Append

namespace WM.Mirror

variable {W : Type} [AddCommGroup W]

def built (E : Edges W) (s : Map) :=
  let a := layout E s
  (make a E,a.2)

namespace P
open Machine Machine.Code
open Machine.Cmd (onInput)
variable [One W] [Mul W] [Div W] [LinearOrder W]

abbrev Build (W : Type) := Edges W × ℕ
abbrev Pack (W : Type) := ℕ × Edges W × Edges W

def forward : Cmd W (reading fun (x : Build W × Edge W) s =>
    Mirror.forward (x.1.2,s) x.2) :=
  (onInput (arg.snd.snd.fst.seq left) rank).bind <|
  (onInput (arg.fst.snd.snd.snd.fst.seq right) rank).bind <|
    .pure (((nat 4).binary arg.fst.fst.snd.fst .mulI).pair
      (arg.fst.snd.pair (arg.snd.pair ((atom .zero).binary arg.fst.fst.snd.snd.snd.snd .minus))))

def reverse : Cmd W (reading fun (x : Build W × Edge W) s =>
    Mirror.reverse (x.1.2,s) x.2) :=
  (onInput (arg.snd.snd.fst.seq left) rank).bind <|
  (onInput (arg.fst.snd.snd.snd.fst.seq right) rank).bind <|
    .pure ((((nat 4).binary arg.fst.fst.snd.fst .mulI).binary (atom .oneI) .plusI).pair
      (arg.snd.pair (arg.fst.snd.pair ((atom .zero).binary arg.fst.fst.snd.snd.snd.snd .minus))))

def diag : Code W (fun x : Pack W × ℕ => Mirror.diag x.2 (W := W)) :=
  (((nat 4).binary arg.snd .mulI).binary (nat 2) .plusI).pair
    (arg.snd.pair (arg.snd.pair (atom .zero)))

def links : Code W (fun x : Pack W => (List.range x.1).map (Mirror.diag (W := W))) :=
  (arg.fst.seq range).map diag

def pack : Code W (fun x : Pack W =>
    ((x.1,x.1),x.2.1 ++ x.2.2 ++ (List.range x.1).map (Mirror.diag (W := W)))) :=
  (arg.fst.pair arg.fst).pair ((arg.snd.fst.append arg.snd.snd).append links)

def send : Cmd W (fun (x : Build W) s => (make (x.2,s) x.1,s)) :=
  (Cmd.readMap arg.fst forward).bind <|
  (onInput arg.fst (Cmd.readMap arg.fst reverse)).bind <|
  .pure ((arg.fst.fst.snd.pair (arg.fst.snd.pair arg.snd)).seq pack)

def built : Cmd W (fun (E : Edges W) s => Mirror.built E s) :=
  layout.bind send

theorem links_time (x : Pack W) : links.time x ≤ 130*x.1+25 := by
  have := range_time (W := W) x.1
  unfold links
  apply le_trans (map_le _ _ _ 52 ?_)
  · scalar_time
    rw [List.length_range]
    omega
  · intros; unfold diag; mirror_time; omega

theorem pack_time (x : Pack W) :
    pack.time x ≤ 76*x.2.1.length+38*x.2.2.length+130*x.1+55 := by
  unfold pack
  rw [time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (append_le _ _ _) _) _)
  have h := append_le (arg.snd.fst (Γ := Pack W) (W := W)) arg.snd.snd x
  have k := links_time x
  simp only [arg,fst,snd,time_pair,time_seq,time_atom,WM.Machine.Op.steps,List.length_append] at h ⊢
  omega

theorem send_time (x : Build W) (s : Map) :
    send.time x s ≤ 610*x.1.length+130*x.2+125 := by
  have hl : (Cmd.readMap arg.fst forward).time x s ≤ 240*x.1.length+15 := by
    apply le_trans (Cmd.readMap_le _ _ _ _ 175 ?_)
    · scalar_time; omega
    · intros; unfold forward right left rank; mirror_time; omega
  have hr : (Cmd.readMap arg.fst reverse).time x s ≤ 240*x.1.length+15 := by
    apply le_trans (Cmd.readMap_le _ _ _ _ 175 ?_)
    · scalar_time; omega
    · intros; unfold reverse right left rank; mirror_time; omega
  have hp := pack_time (x.2,x.1.map (fun a => Mirror.forward (x.2,s) a),x.1.map (fun a => Mirror.reverse (x.2,s) a))
  simp only [List.length_map] at hp
  simp only [arg,fst] at hl hr
  unfold send
  mirror_time
  omega

theorem built_time (G : Instance W) (s : Map) :
    built.time G.edges s ≤ 1210*G.m+160 := by
  have h := layout_time G.edges s
  have k := send_time (G.edges,(Mirror.layout G.edges s).1) (Mirror.layout G.edges s).2
  have ha := (layout_spec G s).size
  unfold built
  rw [Cmd.time_bind]
  dsimp only at k
  unfold Instance.m at *
  omega

end P
end WM.Mirror
