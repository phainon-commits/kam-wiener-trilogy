import KAM.III.ProfileQuadratic

/-! The second-order coefficient of the first harmonics. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory
open scoped ComplexConjugate

theorem quadraticApprox_formula (p : Phase) (j : ℤ) :
    unitCoeff (quadraticApprox p) j = (if j=0 then 1 else 0) + p.seq j*Complex.I -
      conv p.seq p.seq j/2 := by
  let f := fun x : ℝ => (1:ℂ)+(p.val x:ℂ)*Complex.I
  let g := fun x : ℝ => ((p.val x^2/2:ℝ):ℂ)
  have hF : Continuous f := continuous_const.add
    ((Complex.continuous_ofReal.comp p.continuous).mul continuous_const)
  have hG : Continuous g :=
    Complex.continuous_ofReal.comp ((p.continuous.pow 2).div_const _)
  have he : unitCoeff (quadraticApprox p) j = unitCoeff f j - unitCoeff g j := by
    unfold unitCoeff
    simp only [quadraticApprox,sub_mul]
    exact intervalIntegral.integral_sub ((hF.mul (wave_continuous (-j))).intervalIntegrable _ _)
      ((hG.mul (wave_continuous (-j))).intervalIntegrable _ _)
  rw [he,show unitCoeff f j = _ from coeff_linear_phase p j]
  have hg (x : ℝ) : g x*wave (-j) x = eval (conv p.seq p.seq) x*conj (wave j x)/2 := by
    unfold g
    push_cast
    have hv : (p.val x:ℂ) = eval p.seq x := p.real.eval_real x
    rw [hv,p.stripMem.eval_conv p.stripMem (z:=x) (by simp),wave_conjugate]
    ring
  unfold unitCoeff
  simp_rw [hg]
  rw [intervalIntegral.integral_div,
    (p.stripMem.product p.stripMem le_rfl).1.fourier le_rfl j]

def FirstHarmonic (p : Phase) : Prop := ∀ j : ℤ, j ≠ -1 → j ≠ 1 → p.seq j = 0

theorem first_harmonic_of_vanish {p : Phase} (h : ∀ j : ℤ, 2 ≤ j.natAbs → p.seq j = 0) :
    FirstHarmonic p := by
  intro j h₁ h₂
  by_cases hj : j=0
  · exact hj ▸ p.mean_zero
  · exact h j (by omega)

theorem first_cost {p : Phase} (hp : FirstHarmonic p) : p.cost = 2*‖p.seq 1‖ := by
  unfold Phase.cost KAM.I.Wiener.size
  rw [tsum_eq_sum (s:=({1,-1}:Finset ℤ)) (fun j hj => by
    have h₁ : j ≠ -1 := by intro he; exact hj (by simp [he])
    have h₂ : j ≠ 1 := by intro he; exact hj (by simp [he])
    simp [hp j h₁ h₂])]
  norm_num [KAM.I.Wiener.weight,p.real 1,Complex.norm_conj]
  ring

theorem first_square {p : Phase} (hp : FirstHarmonic p) (j : ℤ) :
    conv p.seq p.seq j = p.seq 1*p.seq (j-1)+p.seq (-1)*p.seq (j+1) := by
  unfold conv
  rw [tsum_eq_sum (s:=({1,-1}:Finset ℤ)) (fun j hj => by
    have h₁ : j ≠ -1 := by intro he; exact hj (by simp [he])
    have h₂ : j ≠ 1 := by intro he; exact hj (by simp [he])
    simp [hp j h₁ h₂])]
  norm_num [sub_neg_eq_add]

def quadraticShape (z : ℝ) (j : ℤ) : ℝ :=
  if j=0 then 1-z^2/4 else if j=1 ∨ j= -1 then z/2 else
    if j=2 ∨ j= -2 then z^2/8 else 0

theorem first_quadratic_norm {p : Phase} (hp : FirstHarmonic p) (hz : p.cost ≤ 1) (j : ℤ) :
    ‖unitCoeff (quadraticApprox p) j‖ = quadraticShape p.cost j := by
  have hz₀ := p.cost_nonneg
  have hnorm₀ : ‖p.seq 1‖ ≤ 1 := by rw [first_cost hp] at hz; linarith
  have hn : p.seq (-1) = conj (p.seq 1) := p.real 1
  have hprod : p.seq 1*p.seq (-1) = (‖p.seq 1‖^2:ℝ) := by
    rw [hn,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [quadraticApprox_formula,first_square hp]
  by_cases h0 : j=0
  · subst j
    norm_num [quadraticShape,p.mean_zero,mul_comm (p.seq (-1)),hprod,first_cost hp]
    rw [← Complex.ofReal_pow]
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith [norm_nonneg (p.seq 1)])]
    ring
  by_cases h1 : j=1
  · subst j
    norm_num [quadraticShape,p.mean_zero,hp 2 (by omega) (by omega),first_cost hp]
  by_cases h₁ : j= -1
  · subst j
    norm_num [quadraticShape,p.mean_zero,hp (-2) (by omega) (by omega),first_cost hp,hn]
  by_cases h2 : j=2
  · subst j
    norm_num [quadraticShape,hp 2 (by omega) (by omega),hp 3 (by omega) (by omega),
      norm_mul,norm_div,first_cost hp]; ring
  by_cases h₂ : j= -2
  · subst j
    norm_num [quadraticShape,hp (-2) (by omega) (by omega),hp (-3) (by omega) (by omega),
      norm_mul,norm_div,first_cost hp,hn]; ring
  · rw [hp j h₁ h1, hp (j-1) (by omega) (by omega), hp (j+1) (by omega) (by omega)]
    simp [quadraticShape,h0,h1,h₁,h2,h₂]

end KAM.III.Profile


