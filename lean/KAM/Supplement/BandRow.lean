import KAM.Supplement.BandTransport
import KAM.II.LagRows

/-! The shifted-contour estimate on one transported input frequency. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III MeasureTheory

theorem band_transported_row {ω ρ : ℝ} {F u : Strip.Seq} (hu : Solution ω ρ F u)
    (hreal : RealSeq u) (hdd : Mem ρ (D (D u))) (q i : ℤ) {y B C G : ℝ}
    (hy : |y| < ρ) (hD : 0 < G)
    (hB : size ρ (D (D u)) ≤ B)
    (hgap : ∀ x : ℝ, G ≤ ‖(q:ℂ)*eval (Newton.slope u) ((x:ℂ)+(y:ℂ)*Complex.I)-i‖)
    (hC : Real.exp (4*Real.pi * |(q:ℝ)| * |y|) ≤ C) :
    ‖conv (Newton.slope u) (carrier q u) i‖ ≤
      (|(i:ℝ)| * B*C/(2*Real.pi*G^2))*Real.exp (2*Real.pi*i*y) := by
  let z (x : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I
  let A (x : ℝ) := eval (Newton.slope u) (z x)
  let A' (x : ℝ) := eval (D (D u)) (z x)
  let E (x : ℝ) := wave q (Newton.lift u (z x))*wave (-i) x
  have hρ : 0 ≤ ρ := (abs_nonneg y).trans hy.le
  have hZ (x : ℝ) : |(z x).im| < ρ := by simpa [z] using hy
  have hz' (x : ℝ) : HasDerivAt z 1 x := by
    simpa only [z,id_eq,Complex.ofReal_one] using ((hasDerivAt_id x).ofReal_comp).add_const ((y:ℂ)*Complex.I)
  have hDc : Continuous A' := continuous_iff_continuousAt.mpr (fun x =>
    ((hdd.hasDeriv (hZ x)).continuousAt.comp (hz' x).continuousAt))
  have hAr (x : ℝ) : HasDerivAt A (A' x) x := by
    have h := (hu.deriv.hasDeriv (hZ x)).scomp x (hz' x)
    have hfun : A = fun v => 1+(eval (D u) ∘ z) v := by
      funext v
      exact eval_slope hu.deriv (hZ v).le
    rw [hfun]
    simpa only [smul_eq_mul,one_mul,A',D] using h.const_add 1
  have hFr (x : ℝ) : HasDerivAt E (mode 1*((q:ℂ)*A x-i)*E x) x := by
    have hl : HasDerivAt (Newton.lift u ∘ z) (A x) x := by
      simpa only [smul_eq_mul,one_mul,A] using
        (Newton.deriv_lift hu.mem hu.deriv (hZ x)).scomp x (hz' x)
    have hq := (wave_deriv_lag q (Newton.lift u (z x))).scomp x hl
    have hi := (wave_deriv_lag (-i) (x:ℂ)).comp_ofReal
    have hh := hq.mul hi
    have hValue : mode 1*((q:ℂ)*A x-i)*E x =
        (A x*(mode q*wave q (Newton.lift u (z x))))*wave (-i) x+
          wave q (Newton.lift u (z x))*(mode (-i)*wave (-i) x) := by
      simp only [E,mode,Int.cast_neg,Int.cast_one]
      push_cast
      ring
    change HasDerivAt ((wave q ∘ (Newton.lift u ∘ z)) * fun v : ℝ => wave (-i) (v:ℂ)) _ x
    simpa only [Function.comp_apply,smul_eq_mul,hValue] using hh
  have hAp : A 1=A 0 := by
    have h := eval_periodic (Newton.slope u) ((y:ℂ)*Complex.I)
    simpa only [z,A,Complex.ofReal_one,Complex.ofReal_zero,zero_add,add_comm (1:ℂ)] using h
  have hEp : E 1=E 0 := by
    have h := eval_periodic u ((y:ℂ)*Complex.I)
    have he : Newton.lift u (z 1) = Newton.lift u (z 0)+1 := by
      simp only [z,Complex.ofReal_one,Complex.ofReal_zero,zero_add,add_comm (1:ℂ),Newton.lift,h]
      ring
    simp only [E,he,wave_period_lag,Complex.ofReal_one,Complex.ofReal_zero,wave_one,wave_zero,mul_one]
  have hFB (x : ℝ) : ‖E x‖ ≤ C := by
    change ‖wave q (Newton.lift u (z x))*wave (-i) x‖ ≤ C
    rw [norm_mul,wave_real,mul_one]
    have ht := Shell.real_height hu hreal (hZ x)
    have h := wave_norm ht q
    refine h.trans ?_
    have he : |(z x).im|=|y| := by simp [z]
    rw [weight,he,show 2*Real.pi*(2*|y|) * |(q:ℝ)| = 4*Real.pi * |(q:ℝ)| * |y| by ring]
    exact hC
  have hi := band_transport_integral (q := q) (i := i) hD hAr hDc hFr hAp hEp hgap
    (fun x => (hdd.eval_bound (hZ x).le).trans hB) hFB
  have hA := mem_slope hu.deriv
  have hW := mem_carrier hu.mem hρ q
  have hc := ((hA.product hW hρ).1.restrict hy.le).1
  refine band_shifted_coefficient hc i ?_
  have he (x : ℝ) : eval (conv (Newton.slope u) (carrier q u)) (z x)*wave (-i) x = A x*E x := by
    rw [hA.eval_conv hW (hZ x).le,eval_carrier hu.mem q (hZ x).le]
    simp only [A,E,mul_assoc]
  change ‖∫ x in (0:ℝ)..1, eval (conv (Newton.slope u) (carrier q u)) (z x)*wave (-i) x‖ ≤ _
  simp_rw [he]
  exact hi

end KAM.Supplement
