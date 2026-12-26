import KAM.III.FlowNear
import KAM.III.FlowAccurate
import KAM.III.FlowShift

/-! The physical correction, with a uniform constant times the actual input radius. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f : X} {ξ ζ : Strip.Seq}

open KAM.III.Moment
variable {n : ℕ}

open KAM.III.Lattice

def directCost := 8*single c₂*offFactor
def jetCost := (2*Real.pi)^3*directCost

theorem directCost_pos : 0 < directCost := by
  have hh := single_pos c₂
  have hj := offFactor_pos
  unfold directCost
  positivity

theorem jetCost_pos : 0 < jetCost := mul_pos (by positivity) directCost_pos

structure Physical (U : ℕ) (ω p t : ℝ) (J : Strip.Seq) : Prop where
  real : RealSeq J
  periodic : Function.Periodic (value J) 1
  jets : ∀ k : ℕ, k ≤ 3 → ∀ x : ℝ,
    |iteratedDeriv k (value J) x| ≤ jetCost*U^(k+2)*High.gamma p t
  orbit : ∀ θ : ℝ, Near U ω p θ → ∀ R : ℝ, 0 ≤ R → R ≤ lStar p → ∀ x : ℝ,
    R*|value J (x+θ)-value J x| ≤ p^(-0.06:ℝ)

variable (s : Stage h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ)
include s b g

theorem physical_strip :
    let U := h.U (j+1)
    let u := slowLift ω K f
    let Z := current ω u ξ
    Control 4 U (2*spare L) (idirect U ω u ξ Z)
      (directCost*(U:ℝ)^2*High.gamma (h.P (j+1)) t) := by
  exact ((passage_of_stage s b).id_est (s.inputs b g)).weaken
    (by unfold directCost directBound partRate; ring_nf; exact le_rfl)

theorem orbit_control :
    let U := h.U (j+1)
    let p := (h.P (j+1):ℝ)
    let u := slowLift ω K f
    let Z := current ω u ξ
    let J := idirect U ω u ξ Z
    ∀ θ, Near U ω p θ → ∀ R : ℝ, 0 ≤ R → R ≤ lStar p → ∀ x : ℝ,
      R*|value J (x+θ)-value J x| ≤ p^(-0.06:ℝ) := by
  intro U p u Z J θ hθ R hR hL x
  obtain ⟨k,i,hk,hi⟩ := hθ.approx
  have w := passage_of_stage s b
  have hh := s.inputs b g
  have ht : 0 < 2*spare L := by linarith [w.room]
  have he : 2*spare L ≤ reach L := by rw [reach_eq]; linarith [w.room]
  have h₀ := hh.orbit_est hw (Relative.prefix_real ω f K) g.real ht he
    (w.direct_est hh) hθ.cells k i x
  have hU := Under.pair h (j+1)
  have hb := b.orbit hU (b.off hU s.ht.le s.one)
    ⟨b.one,abs_nonneg _,hk⟩ ⟨b.one,abs_nonneg _,hi⟩ ⟨b.one,abs_nonneg _,hθ.local_shift⟩
  exact (mul_le_mul hL h₀ (abs_nonneg _) (hR.trans hL)).trans hb.le

theorem physical :
    let U := h.U (j+1)
    let u := slowLift ω K f
    let Z := current ω u ξ
    Physical U ω (h.P (j+1)) t (idirect U ω u ξ Z) := by
  refine ⟨(corrections_real s b g).2,value_periodic _,?_,orbit_control s b g⟩
  intro k hk x
  have w := passage_of_stage s b
  have hr : 0 < 2*spare L := by linarith [w.room]
  refine ((physical_strip s b g).physical_iter w.scale hr (by omega : k ≤ 4) x).trans ?_
  rw [mul_pow,jetCost,pow_add]
  have h₁ := pow_le_pow_right₀ (show 1 ≤ 2*Real.pi by linarith [Real.two_le_pi]) hk
  have h₂ := directCost_pos
  have h₃ := gamma_nn b.pos s.ht.le
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ h₂.le) (by positivity)) h₃)

end KAM.III.Flow
