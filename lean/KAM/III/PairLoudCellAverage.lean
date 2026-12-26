import KAM.III.PairLoudCoordinate
import KAM.III.CellFolding

noncomputable section
namespace KAM.III.History.LoudPhase
open Set MeasureTheory Finset KAM.II.Packet

theorem integral_eq_on_support {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∉ Ioc a b, f x=0) : (∫ x in a..b, f x)=∫ x, f x := by
  rw [intervalIntegral.integral_of_le hab,← integral_indicator measurableSet_Ioc]
  congr 1
  funext x
  by_cases hx : x ∈ Ioc a b
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx,h x hx]

/-- Exact cell assembly. Each real shift of the fast coordinate has
Jacobian one in its cell, and the common rescaling contributes 1/U. -/
theorem cell_phase_average {U : ℕ} (hU : 0 < U)
    {F : ℝ → ℂ} (hF : Continuous F) (C : ℕ → ℝ → ℂ) (s : ℕ → ℝ) (phase : ℝ → ℝ)
    (hC : ∀ n < U, Integrable (fun y => C n y*waveR (phase y)))
    (hSup : ∀ n < U, ∀ y ∉ Ioc (s n) (1+s n), C n y=0)
    (hEq : ∀ n < U, ∀ t ∈ Ioc (0:ℝ) 1,
      F (((n:ℝ)+t)/U)=C n (t+s n)*waveR (phase (t+s n))) :
    (∫ x in (0:ℝ)..1, F x)=
      (U:ℝ)⁻¹ • ∫ y, (∑ n ∈ range U, C n y)*waveR (phase y) := by
  let r (n : ℕ) := (n:ℝ)/U
  have hr : r U=1 := div_self (by exact_mod_cast hU.ne')
  have hdiv : (U:ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  have hSum := intervalIntegral.sum_integral_adjacent_intervals
    (μ:=volume) (a:=r) (n:=U) (fun _ _ => hF.intervalIntegrable _ _)
  rw [show r 0=0 by simp [r],hr] at hSum
  rw [← hSum]
  rw [show (fun y => (∑ n ∈ range U, C n y)*waveR (phase y)) =
    fun y => ∑ n ∈ range U, C n y*waveR (phase y) by
      funext y; rw [sum_mul], integral_finsetSum (range U) (fun n hn => hC n (mem_range.mp hn)),smul_sum]
  apply sum_congr rfl
  intro n hn
  let G (t : ℝ) := F (((n:ℝ)+t)/U)
  let H (t : ℝ) := C n t*waveR (phase t)
  have hScale : (∫ x in r n..r (n+1), F x) = (U:ℝ)⁻¹ • ∫ t in (0:ℝ)..1, G t := by
    unfold G
    have h1 : (fun t : ℝ => F (((n:ℝ)+t)/U)) = fun t => F ((t+(n:ℝ))/U) := by
      funext t; rw [add_comm]
    rw [h1,intervalIntegral.integral_comp_add_right (fun y => F (y/U)),
      intervalIntegral.integral_comp_div F hdiv,smul_smul,inv_mul_cancel₀ hdiv,one_smul]
    simp [r,add_comm]
  rw [hScale]
  congr 1
  have hOne : (∫ t in (0:ℝ)..1, G t) = ∫ t in (0:ℝ)..1, H (t+s n) := by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc (hEq n (mem_range.mp hn))
  rw [hOne,intervalIntegral.integral_comp_add_right,zero_add]
  exact integral_eq_on_support (by linarith) (fun t ht => by
    simp [H,hSup n (mem_range.mp hn) t ht])

end KAM.III.History.LoudPhase
