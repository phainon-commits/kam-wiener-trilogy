import KAM.III.FlowPhysical
import KAM.I.ShellReal

/-! The actual normalized real lift, the projected chart including its mean and the two corrections. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

open KAM.III.Moment
variable {n : ℕ}

open KAM.III.Lattice

structure Reduction (ω t : ℝ) (U : ℕ) (p : ℝ) (K L : ℕ) (f : X)
    (ξ J B : Strip.Seq) : Prop where
  chart : Link ω t K L f ξ
  periodic : Function.Periodic (value (keep U ξ)) (1/U)
  transmitted : Transmission U p J
  physical : Physical U ω p t B
  identity : ∀ x : ℝ, |Shell.realLift (axis ω r 0 f) x -
      Shell.realLift (slowLift ω K f) (x+value (keep U ξ) x) -
      torus U J x (U*x) - value B x| ≤ p^(-2.18:ℝ)

theorem Stage.reduction (s : Stage h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ) :
    let U := h.U (j+1)
    let p := (h.P (j+1):ℝ)
    let u := slowLift ω K f
    let Z := current ω u ξ
    Reduction ω t U p K L f ξ (it U ω u ξ Z) (idirect U ω u ξ Z) := by
  intro U p u Z
  have w := passage_of_stage s b
  have hr : 0 < 2*Flow.spare L := by linarith [w.room]
  have ht := transmission b w.Upos (Under.pair h _) hr
    (transmitted_strip s b g) (corrections_real s b g).1
  have hv : Function.Periodic (value (keep U ξ)) (1/U) := by
    simpa using keep_period w.Upos g.mem (Relative.width_pos s.Lpos).le 1
  refine ⟨g,hv,ht,physical s b g,?_⟩
  intro x
  have hs := transfer_strip s b g x (by
    change |(x:ℂ).im| ≤ Flow.spare L
    simpa using w.room.le)
  have ha : RealSeq (axis ω r 0 f) := (Jet.unpack_real _ _).2
  have hl : RealSeq u := Relative.prefix_real ω f K
  have hk := keep_real U g.real
  have hJ : RealSeq (it U ω u ξ Z) := (corrections_real s b g).1
  have hB : RealSeq (idirect U ω u ξ Z) := (corrections_real s b g).2
  rw [torus_diag,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    Complex.ofReal_sub,Complex.ofReal_sub,Shell.axis_embedding ha,Shell.axis_embedding hl,
    Complex.ofReal_add]
  simp only [value,hk.eval_real,hJ.eval_real,hB.eval_real]
  exact hs.trans (Real.rpow_le_rpow_of_exponent_le b.one (by norm_num : (-2.29:ℝ) ≤ -2.18))

end KAM.III.Flow
