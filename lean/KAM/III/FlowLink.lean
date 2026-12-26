import KAM.III.FlowStage

/-! The chart and high force of a genuine finite solution. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}


structure Link (ω t : ℝ) (K L : ℕ) (f : X) (ξ : Strip.Seq) : Prop where
  low : ‖f‖ ≤ t
  finite : proj L f = f
  mem : Mem (Slow.width L) ξ
  small : size (Slow.width L) ξ ≤ radius K
  real : RealSeq ξ
  chart : Relative.IsChart (Relative.prefixLift ω f K) (axis ω r 0 f) ξ

def highEval (ω : ℝ) (K : ℕ) (f : X) (z : ℂ) :=
  eval (Jet.unpack r (f-proj K f)) (Newton.lift (axis ω r 0 f) z)

theorem Stage.new (s : Stage h C t j K L) (hf : ‖f‖ ≤ t) (hp : proj L f = f) :
    ∃ ξ, Link ω t K L f ξ := by
  have h₁ := High.costD_pos 0
  have hb : 2*High.costD 0*(8*‖f‖) ≤ 1/512 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (by norm_num)) (by positivity)).trans s.spare
  have h₂ : 2*High.costD 0*‖f‖ ≤ 1/512 :=
    (mul_le_mul_of_nonneg_left (show ‖f‖ ≤ 8*‖f‖ by linarith [norm_nonneg f])
      (by positivity)).trans hb
  obtain ⟨ξ,b,hx⟩ := Relative.good_prefix h s.reg (j+1) (s.force_small hf) h₂ s.split s.lo s.hi
  have hk := Relative.spare s.big (by positivity) hb s.Kpos s.Ku
  have he := b.eqn
  unfold Relative.prefixLift at he
  rw [hp] at he
  refine ⟨ξ,hf,hp,b.mem,hx.trans ?_,b.real,he⟩
  rw [radius,le_div_iff₀ (by norm_num)]
  unfold High.gamma at hk ⊢
  linarith only [hk]

theorem Link.box (x : Link ω t K L f ξ) (s : Stage h C t j K L) :
    Box (radius L) (radius K) ξ := by
  have hn := radius_pos s.Lpos
  have h₁ := (le_add_of_nonneg_right hn.le).trans (radius_le s.Lpos)
  have hr := x.mem.restrict h₁
  exact ⟨hn.le,radius_anti s.Kpos s.lo,hr.1,hr.2.trans x.small⟩

theorem Link.solution (x : Link ω t K L f ξ) (s : Stage h C t j K L) :
    Solution ω ((1/32:ℝ)/L) (Jet.unpack r f) (axis ω r 0 f) :=
  (finite_prefix s.reg hw le_rfl s.Lpos (s.force_small x.low) x.finite).1

theorem radius_gap (hL : 0 < L) : radius L < (1/32:ℝ)/L := by
  exact ((le_add_of_nonneg_right (radius_pos hL).le).trans (radius_le hL)).trans_lt
    (div_lt_div_of_pos_right (by norm_num) (by positivity))

theorem Link.height (x : Link ω t K L f ξ) (s : Stage h C t j K L) {z : ℂ}
    (hz : z ∈ tube (radius L)) :
    Newton.lift (axis ω r 0 f) z ∈ tube (1/(L:ℝ)) := by
  have hl := s.Lpos
  have he := Shell.real_height (x.solution s) (Jet.unpack_real _ _).2 (lt_of_le_of_lt hz (radius_gap hl))
  refine he.trans ?_
  have ht : |z.im| < (1/32:ℝ)/L := lt_of_le_of_lt hz (radius_gap hl)
  have h' : (1/32:ℝ)/L = (1/32)*(1/(L:ℝ)) := by ring
  linarith [show 0 < 1/(L:ℝ) by positivity]

theorem Link.path (x : Link ω t K L f ξ) (s : Stage h C t j K L) :
    Path ω (Jet.unpack r (proj K f)) (Relative.prefixLift ω f K) ξ
      (axis ω r 0 f) (radius L) (radius K) (highEval ω K f) := by
  refine ⟨x.box s,x.chart,?_⟩
  intro z hz
  have hh := x.height s hz
  have he := (x.solution s).exact_eq z (le_trans hz (radius_gap s.Lpos).le)
  have h₀ := (force_of_proj r x.finite).1 (1/L)
  have h₁ := (force_of_proj r (Wiener.proj_idem K f)).1 (1/L)
  rw [highEval,map_sub,h₀.eval_sub h₁ hh]
  unfold defect at he ⊢
  linear_combination he

theorem Link.path_at (x : Link ω t K L f ξ) (s : Stage h C t j K L) (hfg : proj K g = proj K f) :
    Path ω (Jet.unpack r (proj K g)) (Relative.prefixLift ω g K) ξ
      (axis ω r 0 f) (radius L) (radius K) (highEval ω K f) := by
  rw [Relative.prefixLift,hfg]
  exact x.path s

end KAM.III.Flow
