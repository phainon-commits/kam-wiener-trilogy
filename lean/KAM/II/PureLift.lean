import KAM.II.PureUniform

noncomputable section
namespace KAM.II.Pure
open I I.Strip I.Newton MeasureTheory

def scaledLift (q : ℕ) (u : Seq) (x : ℝ) : ℝ :=
  Shell.realLift u ((q:ℝ)*x) / (q:ℝ)

theorem scaled_force (q : ℕ) (hq : 0 < q) (r m : ℝ) (z : ℂ) (hz : ‖z‖ = 1) (x : ℝ) :
    Shell.realForce (unitWave (m*(q:ℝ)^(1-r)) z) ((q:ℝ)*x) =
      (q:ℝ)*Shell.realForce (Jet.unpack r (m • cosine q z hz)) x := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have h : (q:ℝ)^(1-r) = (q:ℝ) * (q:ℝ)^(-r) := by
    rw [sub_eq_add_neg,Real.rpow_add hq',Real.rpow_one]
  rw [Shell.realForce, Shell.realForce, h, eval_unitWave, Shell.real_scalar,
    unpack_cosine r q hq z hz]
  push_cast
  rw [← harmonic_scale_eval]
  change ((m:ℂ) * ((q:ℂ)*(((q:ℝ)^(-r) : ℝ):ℂ)) * eval (harmonic q z) x).re = _
  rw [show ((q:ℝ)^(-r) • harmonic q z : Seq) =
    ((((q:ℝ)^(-r):ℝ):ℂ) • harmonic q z) by rfl]
  rw [eval_scale, eval_scale, ← Complex.ofReal_natCast]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  ring

theorem scaled_real_solution {q : ℕ} (hq : 0 < q) (ω r m : ℝ) (z : ℂ) (hz : ‖z‖ = 1)
    {u : Seq} {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : Solution ((q:ℝ)*ω) ρ
      (unitWave (m*(q:ℝ)^(1-r)) z) u) (hur : RealSeq u) :
    LiftSolution ω (Shell.realForce (Jet.unpack r (m • cosine q z hz))) (scaledLift q u) := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hS := Shell.axis_solution (shrink_solution hu hρ) hur
  have hg : Continuous (fun x => Shell.realLift u x - x) := hS.cont.sub continuous_id
  refine ⟨(hS.cont.comp (continuous_const.mul continuous_id)).div_const _,?_,?_,?_⟩
  · intro x
    have hdeg (y : ℝ) : ∀ n : ℕ, Shell.realLift u (y+n) = Shell.realLift u y+n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, ← add_assoc, hS.degree, ih, add_assoc]
    unfold scaledLift
    rw [mul_add, mul_one, hdeg, add_div, div_self hq'.ne']
  · intro x
    unfold scaledLift
    have hR := hS.eqn ((q:ℝ)*x)
    have he := scaled_force q hq r m z hz (Shell.realLift u ((q:ℝ)*x)/(q:ℝ))
    rw [show (q:ℝ)*(Shell.realLift u ((q:ℝ)*x)/(q:ℝ)) = Shell.realLift u ((q:ℝ)*x) by
      field_simp [hq'.ne']] at he
    rw [he] at hR
    calc
      _ = (Shell.realLift u ((q:ℝ)*x+q*ω) + Shell.realLift u ((q:ℝ)*x-q*ω) -
        2*Shell.realLift u ((q:ℝ)*x))/(q:ℝ) := by simp only [mul_add,mul_sub]; ring
      _ = _ := by rw [hR]; field_simp [hq'.ne']
  · let F : ℝ → ℝ := fun y => Shell.realLift u y-y
    have hfc : Continuous F := hg
    have hfun : (fun x => scaledLift q u x - x) = fun x => F ((q:ℝ)*x)/(q:ℝ) := by
      funext x
      unfold scaledLift F
      field_simp [hq'.ne']
    rw [hfun,intervalIntegral.integral_div,intervalIntegral.integral_comp_mul_left F hq'.ne',
      mul_zero,mul_one]
    have hj := hS.periodic.intervalIntegral_add_zsmul_eq (q:ℤ) 0
      (fun a b => hfc.intervalIntegrable a b)
    have hQ : (∫ x in (0:ℝ)..(q:ℝ), F x) = 0 := by
      simpa only [F,Int.cast_natCast,zsmul_eq_mul,mul_one,zero_add,hS.mean,mul_zero] using hj
    rw [hQ,smul_zero,zero_div]

theorem actual_pure_lift {ω τ γ C r s : ℝ} (h : Shell.Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) {q : ℕ} (hq : 0 < q) {m : ℝ} (hm : 0 ≤ m)
    (hms : m ≤ Shell.small τ C r) (z : ℂ) (hz : ‖z‖ = 1)
    {u : Seq} {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : Solution ((q:ℝ)*ω) ρ
      (unitWave (m*(q:ℝ)^(1-r)) z) u) (hur : RealSeq u) :
    Shell.realLift (axis ω r s (m • cosine q z hz)) = scaledLift q u := by
  have hp : Wiener.proj q (m • cosine q z hz) = m • cosine q z hz := by rw [map_smul,cosine_proj hq]
  have hn : ‖m • cosine q z hz‖ ≤ Shell.small τ C r := by
    simpa [norm_smul,cosine_norm hq,Real.norm_of_nonneg hm] using hms
  have hA := shrink_solution (finite_prefix h hw hs hq hn hp).1
    (show 0 ≤ (1/32:ℝ)/(q:ℝ) by positivity)
  have hAR : RealSeq (axis ω r s (m • cosine q z hz)) := (Jet.unpack_real _ _).2
  exact (LiftSolution.unique hw (Shell.axis_solution hA hAR) (Shell.axis_increasing hA).1
    (scaled_real_solution hq ω r m z hz hρ hu hur)).symm

end KAM.II.Pure




