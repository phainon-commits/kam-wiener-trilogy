import KAM.II.PacketAverage
import KAM.II.TailBessel

/-! Finite weighted Fourier energy of a differentiable phase. -/
noncomputable section
namespace KAM.II.Packet
open I.Strip
open scoped ComplexConjugate

variable {ψ d : ℝ → ℝ} {D : ℝ}

theorem slope_fourier (hd : ∀ x, HasDerivAt ψ (d x) x) (hc : Continuous d)
    (hp : Function.Periodic (fun x => waveR (ψ x)) 1) (j : ℤ) :
    (∫ x in (0:ℝ)..1, (d x:ℂ) * waveR (ψ x) * wave (-j) x) =
      (j:ℂ)*packetFourier ψ j := by
  let u := fun x => waveR (ψ x)
  let v := fun x => mode 1*(d x:ℂ)*u x
  have h₁ (x) : HasDerivAt u (v x) x := waveR_deriv (hd x)
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun x => (h₁ x).continuousAt
  have hv : Continuous v := (continuous_const.mul (Complex.continuous_ofReal.comp hc)).mul hu
  have h₂ (x : ℝ) := (wave_deriv_lag (-j) (x:ℂ)).comp_ofReal
  have hy : Continuous (fun x : ℝ => mode (-j)*wave (-j) x) :=
    continuous_const.mul (wave_continuous _)
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) hu.continuousOn (wave_continuous (-j)).continuousOn
    (fun x _ => h₁ x) (fun x _ => h₂ x)
    (hv.intervalIntegrable _ _) (hy.intervalIntegrable _ _)
  have h₃ : u 1 = u 0 := by simpa only [zero_add,u] using hp 0
  have he : mode (-j) = -(mode 1*(j:ℂ)) := by simp [mode];ring
  have hf (x : ℝ) : u x * (mode (-j) * wave (-j) x) =
      mode (-j)*(u x * wave (-j) x) := by ring
  have hg (x : ℝ) : v x * wave (-j) x = mode 1*((d x:ℂ)*u x * wave (-j) x) := by
    unfold v
    ring
  simp_rw [hf,hg] at hh
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    Complex.ofReal_one,Complex.ofReal_zero,wave_one,wave_zero,h₃,sub_self,zero_sub,he] at hh
  have hn : mode 1 ≠ 0 := norm_pos_iff.mp (by rw [norm_mode];norm_num; positivity)
  apply mul_left_cancel₀ hn
  unfold packetFourier
  unfold u at hh
  linear_combination hh

theorem slope_energy (hd : ∀ x, HasDerivAt ψ (d x) x) (hc : Continuous d)
    (hp : Function.Periodic (fun x => waveR (ψ x)) 1)
    (hb : ∀ x, |d x| ≤ D) (S : Finset ℤ) :
    (∑ i ∈ S, (|(i:ℝ)| * ‖packetFourier ψ i‖)^2) ≤ D^2 := by
  have hu : Continuous (fun x => waveR (ψ x)) :=
    continuous_iff_continuousAt.mpr fun x => (waveR_deriv (hd x)).continuousAt
  have hv (x : ℝ) : ‖(d x:ℂ) * waveR (ψ x)‖ ≤ D := by
    rw [norm_mul,waveR,wave_real,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hb x
  have h := partial_bessel ((Complex.continuous_ofReal.comp hc).mul hu) hv S (slope_fourier hd hc hp)
  simpa only [norm_mul,Complex.norm_intCast] using h

end KAM.II.Packet
