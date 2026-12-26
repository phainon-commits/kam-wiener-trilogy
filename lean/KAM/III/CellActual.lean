import KAM.III.CellReady
import KAM.III.SlowCoarse

/-! Simultaneous data for the actual transmitted and physical terms. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

open Wiener (X proj)
open Filter
variable {hw : Irrational ω} {d : SparsePairs hw} {K j : ℕ} {a : X} {ξ : Strip.Seq}


structure Actual (U : ℕ) (ω p t C : ℝ) (u v f g : Strip.Seq) : Prop where
  data : PhysicalData U p C u v f g
  small : 0 < t ∧ t ≤ 1
  period : Function.Periodic (value v) (1/U)
  slow_mem : ∃ r > 0, Mem r u
  fast_mem : ∃ r > 0, Mem r v
  strip : ∃ r > 0, Mem r f ∧ Mem r g
  transmitted : Transmission U p f
  physical : Physical U ω p t g
  chart : ∀ x ∈ Set.Icc 0 (step U), |liftJet v 0 x| ≤ 3*p^(-0.5:ℝ)
  coarse : ∃ B : Polynomial ℝ, Slow.Approximation p u B

theorem actual (s : Stage d C t j K N) (b : Threshold (d.P (j+1)))
    (hp : Large (d.P (j+1))) (hc : Under (d.P (j+1)) jetCost 0.001)
    (hready : Slow.CoarseReady (d.P (j+1))) (a₁ : Link ω t K N a ξ) :
    let U := d.U (j+1)
    let u := slowLift ω K a
    let Z := current ω u ξ
    Actual U ω (d.P (j+1)) t endpointCost u (keep U ξ)
      (it U ω u ξ Z) (idirect U ω u ξ Z) := by
  intro U u Z
  let F := it U ω u ξ Z
  let G := idirect U ω u ξ Z
  have h := s.reduction b a₁
  have r := passage_of_stage s b
  have e := s.inputs b a₁
  have hr : 0 < 2*Flow.spare N := by linarith [r.room]
  have hF : Mem (2*Flow.spare N) F :=
    ((forget_residue r.Upos e.qpos (transmitted_strip s b a₁)).plain r.scale).1
  have hG : Mem (2*Flow.spare N) G := ((physical_strip s b a₁).plain r.scale).1
  have hu := (Relative.prefix_solution s.reg hw (s.force_small a₁.low) s.Kpos).mem
  have hk := s.Kpos
  have hr₀ : 0 < (1/32:ℝ)/K := by positivity
  have ht : Under (d.P (j+1)) (jetCost*t) 0.001 :=
    hc.lower (mul_nonneg hc.nn s.ht.le) (mul_le_of_le_one_right hc.nn s.one)
  have hv := (e.proj.plain r.scale).1
  have hper (i : ℤ) : Function.Periodic (value (keep U ξ)) (node U i) := by
    rw [node_eq]
    exact keep_period r.Upos a₁.mem (Relative.width_pos s.Lpos).le i
  have he := physical_from_strips hp (Under.pair d _) (endpoints s b a₁) ht
    (lift_jet_diff hr₀ hu 0) hper hr hF hG h.transmitted h.physical
  exact ⟨he,⟨s.ht,s.one⟩,h.periodic,⟨_,hr₀,hu⟩,⟨_,reach_pos s.Lpos,hv⟩,
    ⟨_,hr,hF,hG⟩,h.transmitted,h.physical,chart_height s b a₁,
      Slow.coarse_approximation s b hready a₁.low⟩

end KAM.III.Cells
