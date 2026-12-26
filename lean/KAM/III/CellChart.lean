import KAM.III.CellPhysicalData

/-! Recovering the absolute chart and correction estimates used in the rational part. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}


theorem direct_slope (hg : Physical U ω p t g) (hρ : 0 < ρ) (hm : Mem ρ g)
    (x : ℝ) : |evalJet g 1 x| ≤ jetCost*U^3*High.gamma p t := by
  have he : iteratedDeriv 1 (value g) = evalJet g 1 := iteratedDeriv_evalJet hρ hm 1
  rw [← he]
  exact hg.jets 1 (by decide) x

theorem chart_height_generic (hp : 1 ≤ p) (hU : p^(0.5:ℝ) ≤ 2*U)
    (hv : ∀ x, |value v x| ≤ p^(-0.5049:ℝ)) (x : ℝ) (hx : x ∈ Set.Icc 0 (step U)) :
    |liftJet v 0 x| ≤ 3*p^(-0.5:ℝ) := by
  have hp₀ := zero_lt_one.trans_le hp
  have hu : 0 < (U:ℝ) := by linarith [Real.rpow_pos_of_pos hp₀ (0.5:ℝ)]
  have he : step U ≤ 2*p^(-0.5:ℝ) := by
    rw [step,Real.rpow_neg hp₀.le,← div_eq_mul_inv,inv_eq_one_div,
      div_le_div_iff₀ hu (Real.rpow_pos_of_pos hp₀ _),one_mul]
    exact hU
  have hh := (hv x).trans
    (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (-0.5049:ℝ) ≤ -0.5))
  rw [liftJet]
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg hx.1]
  linarith only [hx.2,he,hh]

open Wiener (X)
theorem chart_height {hw : Irrational ω} {d : SparsePairs hw} {j K : ℕ}
    {F : X} {ξ : Strip.Seq} (s : Stage d C t j K L) (b : Threshold (d.P (j+1)))
    (a : Link ω t K L F ξ) (x : ℝ) (hx : x ∈ Set.Icc 0 (step (d.U (j+1)))) :
    |liftJet (keep (d.U (j+1)) ξ) 0 x| ≤ 3*(d.P (j+1):ℝ)^(-0.5:ℝ) := by
  have w := passage_of_stage s b
  have e := s.inputs b a
  refine chart_height_generic b.one (root_P d _) ?_ x hx
  intro y
  have hv := (e.proj.jets w.scale e.start) 0 (by decide) y
  rw [eval_zero,pow_zero,one_mul] at hv
  exact hv.trans (b.chart s.ht.le s.one).le

end KAM.III.Cells
