import Near.Account
import WeightedMatching.Gate.Programs

/-! The tests are part of the code. Their failure selects the exact
finite-size branch, so the proof needs no uncomputed advice. -/
namespace WM.Near
open Machine Machine.Code
open Route.Game.P (width width_time)
open Gate (check select checked passes sizeAt verified)
open Chain (req)
noncomputable section

def assess (t : Plan) (L : ℕ) (u : ℕ × Bool) : Bool :=
  select ((5*t.D,5*ports t^t.H,K t L),(L,2^L),u)

def test (t : Plan) (L : ℕ) :=
  assess t L (check t.D t.J t.H (req (top t L)))

theorem mass {t : Plan} {L : ℕ} (h : 5*ports t^t.H≤2^L) :
    sizeAt t.D L t.H (5*(Ruler.size L:ℝ)) := by
  have ha : (5:ℝ)*(ports t:ℝ)^t.H ≤ Ruler.size L := by
    change 5*ports t^t.H ≤ Ruler.size L at h
    exact_mod_cast h
  have hb : (1:ℝ)≤Ruler.size L := by exact_mod_cast Ruler.size_pos L
  change (ports t:ℝ)^t.H*(5*_) ≤ _
  rw [← mul_assoc,mul_comm _ (5:ℝ)]
  exact (mul_le_mul_of_nonneg_right ha (by positivity : 0≤(Ruler.size L:ℝ))).trans
    (by rw [← pow_two]; exact pow_le_pow_right₀ hb (by decide))

theorem safe {t : Plan} {L : ℕ} (ht : test t L=true) : Good t L := by
  simp only [test,assess,select,Bool.and_eq_true,decide_eq_true_eq,checked] at ht
  obtain ⟨⟨⟨⟨hd,hm⟩,hc⟩,ha⟩,hv⟩ := ht
  have := t.Hpos; have := t.large
  have hL : 16≤L := by omega
  exact ⟨hL,verified (geometry t) t.Dpos hL hd (mass hm) hv,ha,hc⟩

theorem passes_eventually (t : Plan) : ∃ H : ℕ, ∀ L : ℕ, H≤L → test t L=true := by
  obtain ⟨H,hH⟩ := eventual t
  refine ⟨H+5*t.D+5*ports t^t.H,fun L hL => ?_⟩
  have h := hH L (by omega)
  simp only [test,assess,select,Bool.and_eq_true,decide_eq_true_eq,checked]
  exact ⟨⟨⟨⟨by omega,le_trans (show 5*ports t^t.H≤L by omega) Nat.lt_two_pow_self.le⟩,
    h.cap⟩,h.quality⟩,passes h.ready⟩

def fee (t : Plan) (L : ℕ) :=
  (t.H+1)*(800000*(t.D+1)^2+1000*(L+t.J*t.H+10))+
    4000*(t.D+L+ports t+t.H+1)

namespace P
def probe (t : Plan) : Code ℝ (fun L => Gate.check t.D t.J t.H (req (top t L))) :=
  ((Fast.P.n.pair arg).pair (width.pair (atom .zeroI))).seq (Gate.P.check t.D t.J t.H)

def assess (t : Plan) : Code ℝ (fun a : ℕ × ℕ × Bool => Near.assess t a.1 a.2) :=
  let v := (nat (5*t.D)).pair
    (((nat 5).binary ((nat (ports t)).seq (powI t.H)) .mulI).pair (arg.fst.seq (K t)))
  (v.pair ((arg.fst.pair (arg.fst.seq width)).pair arg.snd)).seq Gate.P.select

/-- The product is assembled from three shorter literal programs. -/
def cutoffWith {W : Type} [Field W] [LinearOrder W] (t : Plan) :
    Code W (fun L : ℕ => decide (5*t.D≤L)) :=
  ((nat 5).binary ((nat t.J).binary (nat t.H) .mulI) .mulI).binary arg .leI

def cutoff (t : Plan) : Code ℝ (fun L : ℕ => decide (5*t.D≤L)) := cutoffWith t

def test (t : Plan) : Code ℝ (Near.test t) :=
  (branch (cutoff t) ((probe t).extend (assess t)) (atom (.flag false))).castFun (by
    intro L
    by_cases h : 5*t.D ≤ L
    · simp only [h,decide_true,if_true,Near.test]
    · simp [h,Near.test,Near.assess,Gate.select])

theorem probe_time (t : Plan) (L : ℕ) :
    (probe t).time L≤(t.H+1)*(800000*(t.D+1)^2+1000*(L+t.J*t.H+10))+22*L+550 := by
  have hh := Gate.P.check_time t.D t.J t.H ((Chain.n L,L),2^L,0)
  have := Fast.P.n_time L; have := width_time L
  unfold probe; scalar_time; dsimp only at hh; omega
theorem cutoff_time (t : Plan) (L : ℕ) : (cutoff t).time L ≤ 20*t.D+40 := by
  have hj : t.J ≤ t.D := Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide : 0<16) t.Hpos)
  have hh : t.H ≤ t.D := Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide : 0<96) t.Jpos)
  unfold cutoff cutoffWith; scalar_time; simp only [nat_time]; omega

theorem test_time (t : Plan) (L : ℕ) : (test t).time L ≤ fee t L := by
  have hc := cutoff_time t L
  rw [test,time_castFun,time_branch]
  split
  · have := K_time t L
    have := width_time L; have := probe_time t L
    unfold assess Gate.P.select fee
    scalar_time; simp only [nat_time,powI_time]; omega
  · unfold fee
    rw [time_atom]
    simp only [Op.steps]
    omega
end P

theorem fee_bound (t : Plan) : Growth.Bound t.D 0 (fee t) := by
  have hl := Growth.Bound.log t.D
  have ha := ((((hl.plus (t.J*t.H)).plus 10).times 1000).bump
    (800000*(t.D+1)^2)).times (t.H+1)
  have hb := ((((hl.bump t.D).plus (ports t)).plus t.H).plus 1).times 4000
  exact ha.add hb

end
end WM.Near
