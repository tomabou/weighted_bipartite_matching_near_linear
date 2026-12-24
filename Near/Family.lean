import Near.Seed
import WeightedMatching.Fast.Programs

/-! Compile the recursive reducer at a depth chosen before the input.
The shape, the number of copies and all exponents are independent of L. -/
namespace WM.Near
open Root
open Stage (Limits)
open Chain (Geometry Ready fees loss impl inv params req n)
noncomputable section

structure Plan where
  k : ℕ
  pos : 1 ≤ k

namespace Plan
def H (t : Plan) := 16*t.k
def J (t : Plan) := 96*t.k
def D (t : Plan) := t.J*t.H
def p (t : Plan) := 4*t.k
def degree (t : Plan) := t.D+2*t.J+10*t.H+20

theorem Hpos (t : Plan) : 16 ≤ t.H := by unfold H; have := t.pos; omega
theorem Jpos (t : Plan) : 96 ≤ t.J := by unfold J; have := t.pos; omega
theorem ppos (t : Plan) : 1 ≤ t.p := by unfold p; have := t.pos; omega
theorem large (t : Plan) : 96*t.H ≤ t.D := Nat.mul_le_mul_right _ t.Jpos
theorem Dpos (t : Plan) : 1 ≤ t.D := by have := t.large; have := t.Hpos; omega
theorem slack (t : Plan) : (t.degree+1)*t.p ≤ t.D*(t.p+1) := by
  unfold degree D H J p
  have h := Nat.mul_le_mul_left t.k t.pos
  nlinarith

end Plan

def K (t : Plan) (L : ℕ) := Sizing.root t.D L^(2*t.H+2)
def bits (t : Plan) (L : ℕ) := 4^(t.H+1)*n L+3
def ports (t : Plan) := Cable.width (Canopy.height t.D)
def top (t : Plan) (L : ℕ) : Limits :=
  ⟨n L,L,2^L,5*(Ruler.size L:ℝ),bits t L,ports t,0,t.H⟩
def rate (t : Plan) (L : ℕ) := fees t.D t.J t.H (top t L)
def error (t : Plan) (L : ℕ) := loss t.D t.J t.H (top t L)
def data (t : Plan) (L : ℕ) := params t.D t.J t.H (req (top t L))
def system (t : Plan) := impl t.D t.H
def holds (t : Plan) (L : ℕ) := inv t.D t.J t.H (top t L)

structure Good (t : Plan) (L : ℕ) : Prop where
  large : 16≤L
  ready : Ready t.D t.J t.H (top t L)
  quality : error t L≤K t L
  cap : K t L≤2^L

variable {t : Plan} {L : ℕ}

theorem geometry (t : Plan) : Geometry t.D t.J t.H (top t) :=
  ⟨⟨fun _ => rfl,(Growth.Bound.log _).times 128,
    (Chain.pow_bound t.Dpos).cast (Nat.le_succ _)⟩,fun _ => le_rfl,fun _ => le_rfl,
    fun _ => Nat.zero_add _,fun _ => rfl,⟨5,fun L => by simp [top]⟩⟩

theorem cost_bounds (t : Plan) : Growth.Costs t.D t.J t.H (rate t) :=
  Growth.fees (geometry t).toLevel
theorem error_bound (t : Plan) : Growth.Bound t.D (2*t.H+1) (error t) :=
  Growth.lossBound (geometry t).toLevel
theorem K_bound (t : Plan) : Growth.Bound t.D (2*t.H+2) (K t) :=
  Growth.Bound.rootPow _ _
theorem K_pos (t : Plan) (L : ℕ) : 0<K t L := pow_pos (Sizing.root_pos ..) _

theorem eventual (t : Plan) : ∃ H : ℕ, ∀ L : ℕ, H≤L → Good t L := by
  have h₁ := t.large
  have h₂ := t.Hpos
  have hd : t.J*t.H + 2 ≤ 2*t.D := by change t.D + 2 ≤ 2*t.D; omega
  obtain ⟨u,hu⟩ := (geometry t).ready t.Dpos hd
  obtain ⟨v,hv⟩ := (error_bound t).eventual t.Dpos
  obtain ⟨w,hw⟩ := (K_bound t).compare t.Dpos (p:=1) (q:=1) (by omega)
  refine ⟨16+u+v+w,fun L hL => ⟨by omega,hu L (by omega),?_,?_⟩⟩
  · apply (hv L (by omega)).trans
    rw [K,Sizing.root,Sizing.exponent,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · simpa only [pow_one] using hw L (by omega)

theorem Good.spec (h : Good t L) :
    Stage.Spec (top t L) (rate t L) (error t L) (system t) (data t L) (holds t L) :=
  Chain.spec h.ready
theorem Good.room (_h : Good t L) : Cable.room (bits t L) (n L) :=
  (geometry t).room L

def size (t : Plan) (L : ℕ) : Engine.Size := ⟨n L,bits t L,ports t,t.H,L,2^L,K t L⟩
def cost (t : Plan) (L : ℕ) := (size t L).total (rate t L)
def cfg (t : Plan) (L r : ℕ) := (size t L).cfg r
def run (t : Plan) (i : Fast.Args) :=
  Engine.execute t.H (system t) (cfg t i.1 i.2.1,data t i.1,i.2.2)

variable {G : Graph}

theorem places (h : Good t L) (hg : G.m+G.n≤2^L) (hs : Simple G) :
    (size t L).layout G := by
  refine ⟨hs,⟨h.large,rfl,?_,K_pos ..,h.cap⟩,?_,?_,h.room⟩
  · rw [Scale.size_edges]; exact (Nat.le_add_right _ _).trans hg
  · exact (Nat.le_add_left _ _).trans hg
  · change 2*L+1≤Ruler.digits (n L)
    have := h.large; unfold Ruler.digits n; omega

theorem ready (h : Good t L) (hg : G.m+G.n≤2^L) (hs : Simple G) :
    Engine.Ready (size t L) G (rate t L) (system t) (data t L) (holds t L) :=
  ⟨places h hg hs,Nat.succ_pos _,error t L,Nat.cast_le.mpr h.quality,h.spec⟩

open Machine Machine.Code
open Route.Game.P (width width_time)


def setupFee (t : Plan) (L : ℕ) :=
  (t.H+1)*(230000*(t.D+1)^2+400*(L+t.J*t.H+10)) +
    10000*(t.D+ports t+ports t^t.H+L+K t L+2^L+t.H+1)

namespace P
open Fast.P (n_time)
def bits (t : Plan) : Code ℝ (Near.bits t) :=
  (((nat 4).seq (powI (t.H+1))).binary Fast.P.n .mulI).binary (nat 3) .plusI
def K (t : Plan) : Code ℝ (Near.K t) := (Chain.P.root t.D).seq (powI (2*t.H+2))

def cfg (t : Plan) : Code ℝ (fun a : ℕ × ℕ => Near.cfg t a.1 a.2) :=
  let l := arg.fst
  let b := nat (ports t)
  let k := l.seq (K t)
  let m := l.seq width
  let unit := (b.pair (k.seq toWeight)).seq (Desk.P.unit t.H)
  ((l.seq Fast.P.n).pair (l.seq (bits t))).pair ((b.pair arg.snd).pair
    ((l.pair m).pair ((k.pair (m.seq toWeight)).pair ((k.seq toWeight).pair unit))))
def data (t : Plan) : Code ℝ (Near.data t) :=
  ((Fast.P.n.pair arg).pair (width.pair (atom .zeroI))).seq (Chain.P.params t.D t.J t.H)
def run (t : Plan) : Code ℝ (Near.run t) :=
  (((arg.fst.pair arg.snd.fst).seq (cfg t)).pair ((arg.fst.seq (data t)).pair arg.snd.snd)).seq
    (Engine.P.execute t.H (system t))

theorem bits_time (t : Plan) (L : ℕ) : (bits t).time L≤4*t.H+580 := by
  have := n_time L
  unfold bits; scalar_time; simp only [nat_time,powI_time]; omega
theorem K_time (t : Plan) (L : ℕ) : (K t).time L≤40*(t.D+t.H+L+10) := by
  have := Chain.P.root_time t.D L
  unfold K; scalar_time; rw [powI_time]; omega

theorem cfg_time (t : Plan) (L r : ℕ) :
    (cfg t).time (L,r) ≤
    5000*(t.D+ports t+ports t^t.H+L+Near.K t L+2^L+t.H+1) := by
  have := n_time L; have := bits_time t L; have := K_time t L; have := width_time L
  have := toWeight_time (W:=ℝ) (Near.K t L)
  have := toWeight_time (W:=ℝ) (2^L)
  have := Desk.P.unit_time (ports t) t.H (Near.K t L)
  unfold cfg; scalar_time; simp only [nat_time]; omega

theorem data_time (t : Plan) (L : ℕ) :
    (data t).time L≤(t.H+1)*(230000*(t.D+1)^2+400*(L+t.J*t.H+10)) + 22*L+550 := by
  have hh := Chain.P.params_time t.D t.J t.H ((Chain.n L,L),2^L,0)
  have := width_time L; have := n_time L
  unfold data; scalar_time; dsimp only at hh; omega

theorem run_time (t : Plan) (L r : ℕ) (m l : Root.ListE) :
    (run t).time (L,r,m,l) ≤ (Engine.P.execute t.H (system t)).time
      (Near.cfg t L r,Near.data t L,m,l)+setupFee t L := by
  have := data_time t L; have := cfg_time t L r
  unfold run setupFee; scalar_time
  generalize (2:ℕ)^L = M at *
  omega
end P

theorem run_spec (h : Good t L) (hg : G.m+G.n≤2^L) (hs : Simple G)
    (hp : ∃ E, Perfect G E) :
    Reduced G (run t (L,G.r,seed G.r,G.edges)) ∧
      (P.run t).time (L,G.r,seed G.r,G.edges) ≤ cost t L+setupFee t L := by
  obtain ⟨hr,ht⟩ := (ready h hg hs).completeSeed hp
  exact ⟨hr,(P.run_time ..).trans (Nat.add_le_add_right ht _)⟩
end
end WM.Near
