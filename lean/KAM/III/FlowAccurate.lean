import KAM.III.FlowSavings
import KAM.III.FlowInputs

/-! The lift decomposition on the complex strip with a stronger absolute exponent. -/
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

variable (s : Stage h C t j K L) (b : Threshold (h.P (j+1))) (g : Link ω t K L f ξ)
include s b g

theorem small_off :
    Bound (weight (2*spare L)) (Lattice.drop (h.U (j+1)) ξ)
      ((h.P (j+1):ℝ)^(-1.336:ℝ)) := by
  have w := passage_of_stage s b
  have hU := Under.pair h (j+1)
  have he := b.early hU (b.chart s.ht.le s.one) (b.current s.ht.le s.one) (b.off hU s.ht.le s.one)
  exact (w.early_est (s.inputs b g) rfl).weaken he.le

theorem transfer_strip :
    let U := h.U (j+1)
    let u := slowLift ω K f
    let Z := current ω u ξ
    ∀ w ∈ tube (spare L),
      ‖Newton.lift (axis ω r 0 f) w - Newton.lift u (Newton.lift (keep U ξ) w) -
        eval (it U ω u ξ Z) w - eval (idirect U ω u ξ Z) w‖ ≤ (h.P (j+1):ℝ)^(-2.29:ℝ) := by
  intro U u Z w hw'
  have l := passage_of_stage s b
  have a := s.inputs b g
  have ho := small_off s b g
  have hs : spare L ≤ 2*spare L := by linarith [l.room]
  have ht := ((forget_residue l.Upos a.qpos (l.relay_est a)).plain l.scale).1
  have hd := ((l.direct_est a).plain l.scale).1
  have hi := chart_split a.start hw U (a.chart.plain l.scale).1 a.strip_a a.strip_b
  have hh := (s.anchor g.low).transfer g.chart (s.true_box g) U (ht.restrict hs).1
    (hd.restrict hs).1 (l.final_est a ho) (ho.restrict_strip hs) hi hw'
  exact hh.trans (b.remainder (Under.pair h _) (b.current s.ht.le s.one)).le

theorem transmitted_strip :
    let U := h.U (j+1)
    let p := (h.P (j+1):ℝ)
    let u := slowLift ω K f
    let Z := current ω u ξ
    Bound (hybrid 5 U (slowScale p) (2*spare L)) (it U ω u ξ Z) (p^(-1.336:ℝ)) :=
  ((passage_of_stage s b).it_est (s.inputs b g)).weaken (b.transmitted s.ht.le s.one).le

theorem corrections_real :
    let U := h.U (j+1)
    let u := slowLift ω K f
    let Z := current ω u ξ
    RealSeq (it U ω u ξ Z) ∧ RealSeq (idirect U ω u ξ Z) := by
  have a := s.inputs b g
  have hr := Relative.prefix_real ω f K
  have ha := unit_real.plus (a.composed_real hr g.real).1
  exact a.reals ω hr g.real ((ha.times (ha.translated ω)).times
    ((g.real.translated ω).minus g.real))

end KAM.III.Flow
