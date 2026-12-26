import KAM.III.CellCentralRows
import KAM.III.CellMeasure
import KAM.III.PositiveTransition

/-! Replacing the true lift by its smooth model before splitting into levels. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow KAM.III.Lattice
variable {p w l C t ρ ω : ℝ} {u v f g : Strip.Seq}

variable {M E R K : ℝ} {A : ℝ → ℝ} {I : Arc U} {cls : ℤ → Fin 8} {i₀ : Fin 8}

open KAM.III.Positive
variable {H H₀ : ℝ → ℝ} {S : Finset ℤ}


theorem unit_weight : Weight (fun _ : ℝ => (1:ℝ)) 0 := by
  refine ⟨le_rfl,fun _ => by simp,fun x => (hasDerivAt_const x (1:ℝ)).differentiableAt,?_,?_⟩
  · simp
    exact continuous_const
  simp

theorem coefficient_change (h : Continuous H) (h₀ : Continuous H₀)
    (he : ∀ x, |H x-H₀ x| ≤ t) (L : ℕ) (i : ℤ) :
    ‖coefficient H (fun _ => 1) L i - coefficient H₀ (fun _ => 1) L i‖ ≤
      unitSlope*((L:ℝ)*t) := by
  rw [coefficient,coefficient,← intervalIntegral.integral_sub
    ((integrand_field h unit_weight L i).integrate _ _)
    ((integrand_field h₀ unit_weight L i).integrate _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=unitSlope*((L:ℝ)*t)) ?_).trans_eq
    (by simp)
  intro x _
  dsimp only [integrand]
  rw [Complex.ofReal_one,one_mul,one_mul,← sub_mul,norm_mul]
  have hw : ‖wave (-i) (x:ℝ)‖ ≤ 1 := by
    simpa [Strip.weight] using wave_norm (show |((x:ℝ):ℂ).im| ≤ 0 by simp) (-i)
  refine (mul_le_of_le_one_right (norm_nonneg _) hw).trans ((waveR_lipschitz ..).trans ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg L)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he x) (Nat.cast_nonneg _)) (norm_nonneg _)

def mass (P L : ℕ) (H A : ℝ → ℝ) :=
  ∑ m ∈ target P L, ‖coefficient H A L (row P 0 m)‖

theorem replace (s : Scale P U L l w) (h : Continuous H) (h₀ : Continuous H₀)
    (he : ∀ x, |H x-H₀ x| ≤ (P:ℝ)^(-2.18:ℝ)) :
    mass P L H (fun _ => 1) ≤ mass P L H₀ (fun _ => 1) + (P:ℝ)^(-0.14:ℝ) := by
  have hp := s.toLarge
  have h₁ := central_rows_card s (target_spec P L)
  have hu : Under P unitSlope fee := by
    apply hp.small.lower (norm_nonneg _)
    change ‖mode 1‖ ≤ (1000000:ℝ)
    rw [norm_mode]
    norm_num
    linarith [Real.pi_lt_four]
  have hl := ((hp.power _).lower (Nat.cast_nonneg _) s.size.le).relax s.coarse.2
  have hb := (hu.mul (hl.mul (hp.power (-2.18)))).relax
    (by norm_num [fee] : fee+(1.5154+ -2.18) ≤ -0.66)
  unfold mass
  apply sub_le_iff_le_add'.mp
  rw [← sum_sub_distrib]
  refine (hp.sum h₁ (b:=-0.66) ?_).trans (hp.raise (by norm_num))
  intro i _
  exact (norm_sub_norm_le ..).trans ((coefficient_change h h₀ he L _).trans hb.le)

end KAM.III.Cells
