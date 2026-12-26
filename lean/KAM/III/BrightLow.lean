import KAM.III.BrightCutoff
import KAM.III.PositiveScales

/-! The low window cut directly from a real curvature function. -/
noncomputable section
namespace KAM.III.Bright
open KAM.II.Packet KAM.III.Positive MeasureTheory Set

def lowWeight (g : ℝ → ℝ) (κ u : ℝ) : ℝ := 1-χ (g u/κ)

theorem lowWeight_support {g : ℝ → ℝ} (hg : Continuous g) {κ : ℝ} (hκ : 0 < κ)
    {u : ℝ} (hu : u ∈ tsupport (lowWeight g κ)) : |g u| ≤ 3*κ := by
  have hsub : Function.support (lowWeight g κ) ⊆ {q : ℝ | |g q| ≤ 3*κ} := by
    intro q hq
    change |g q| ≤ 3*κ
    by_contra! h
    have hχ : 3 ≤ |g q/κ| := by
      rw [abs_div,abs_of_pos hκ]
      exact (le_div_iff₀ hκ).2 h.le
    exact (show lowWeight g κ q ≠ 0 from hq) (by rw [lowWeight,cutoff_one hχ,sub_self])
  exact closure_minimal hsub (isClosed_le hg.abs continuous_const) hu

theorem real_curvature_low_window : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {P L : ℕ}, 0 < P →
    ∀ {H d dd g dg : ℝ → ℝ},
    (∀ x, HasDerivAt H (d x) x) →
    (∀ x, HasDerivAt d (dd x) x) → (∀ x, H (x+1)=H x+1) →
    (∀ x, HasDerivAt g (dg x) x) → Continuous dg → Function.Periodic g 1 →
    (∀ x, |dg x| ≤ (P:ℝ)^(0.996:ℝ)) →
    (∀ x, |dd x| ≤ 2*|g x|+(P:ℝ)^(0.05:ℝ)) →
    Summable (fun j => ‖coefficient H (lowWeight g (kappa P)) L (row P 0 j)‖) ∧
      (∑' j, ‖coefficient H (lowWeight g (kappa P)) L (row P 0 j)‖) ≤
        1+C₀*(1+(L:ℝ)/kStar P)*residualScale P := by
  obtain ⟨K,hK,hχ⟩ := cutoff_deriv_bound
  let C₀ := 1536+90*K+990*unitSlope
  have hU : 0 ≤ unitSlope := norm_nonneg _
  refine ⟨C₀,by dsimp [C₀]; positivity,?_⟩
  intro P L hP H d dd g dg hH hd hHper hg hdg hgper hbig hcurv
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hp' := zero_lt_one.trans_le hp
  have hκ : 0 < kappa P := zero_lt_one.trans_le (kappa_ge hp)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  let a := lowWeight g (kappa P)
  let da := fun x => -(deriv χ (g x/kappa P)*(dg x/kappa P))
  let A := K*((P:ℝ)^(0.996:ℝ)/kappa P)
  let D := 11*kappa P
  have hgc := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have ha (x : ℝ) : HasDerivAt a (da x) x := by
    change HasDerivAt ((fun _ : ℝ => (1:ℝ)) - fun t => χ (g t/kappa P))
      (-(deriv χ (g x/kappa P)*(dg x/kappa P))) x
    rw [← zero_sub]
    exact (hasDerivAt_const x (1:ℝ)).sub ((cutoff_hasDeriv _).comp x ((hg x).div_const _))
  have hda : Continuous da :=
    (((cutoff_deriv_continuous.comp (hgc.div_const _)).mul (hdg.div_const _))).neg
  have haper : Function.Periodic a 1 := fun x => by simp only [a,lowWeight,hgper x]
  have habs (x : ℝ) : |a x| ≤ 1 := by
    dsimp only [a,lowWeight]
    have hh := cutoff_range (g x/kappa P)
    exact abs_le.mpr ⟨by linarith [hh.2],by linarith [hh.1]⟩
  have hA (x : ℝ) : |da x| ≤ A := by
    dsimp only [da,A]
    rw [abs_neg,abs_mul,abs_div,abs_of_pos hκ]
    exact mul_le_mul (hχ _) (div_le_div_of_nonneg_right (hbig x) hκ.le)
      (div_nonneg (abs_nonneg _) hκ.le) hK₀
  have hnear : radius P*(P:ℝ)^(0.996:ℝ) ≤ kappa P := by
    rw [radius_pow hp',kappa_pow hp',← Real.rpow_add hp']
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num [b₀,alpha])
  have hsmall (u : ℝ) (hu : ∃ q ∈ tsupport a, |u-q| ≤ 2*radius P) : |dd u| ≤ D := by
    obtain ⟨q,hq,hq'⟩ := hu
    have hqg := lowWeight_support hgc hκ hq
    have hstep := derivative_variation g dg hg _ hbig q (u-q)
    rw [show q+(u-q)=u by ring] at hstep
    have h₂ : |g u-g q| ≤ 2*kappa P := by
      refine hstep.trans ((mul_le_mul_of_nonneg_left hq' (by positivity)).trans ?_)
      calc
        _ = 2*(radius P*(P:ℝ)^(0.996:ℝ)) := by ring
        _ ≤ 2*kappa P := mul_le_mul_of_nonneg_left hnear (by norm_num)
    have hg' := abs_add_le (g u-g q) (g q)
    rw [sub_add_cancel] at hg'
    have hPjet : (P:ℝ)^(0.05:ℝ) ≤ kappa P := by
      rw [kappa_pow hp']
      exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num [b₀,alpha])
    dsimp only [D]
    linarith only [hcurv u,hPjet,hg',h₂,hqg]
  have hmain := (low_window hH hd ha hda hHper haper (L:=L) hP (spread_ge hp)
    (show 0 ≤ A by dsimp [A]; positivity) (show 0 ≤ D by dsimp [D]; positivity)
    habs hA hsmall 0)
  refine ⟨hmain.1,hmain.2.trans ?_⟩
  have hmass : (∫ x in (0:ℝ)..1, |a x|) ≤ 1 := by
    have hc := continuous_iff_continuousAt.mpr fun x => (ha x).continuousAt
    have hi := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1)
      zero_le_one (hc.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun x _ => habs x)
    simpa using hi
  have hAres : radius P*A ≤ K*residualScale P := by
    have hpA : (P:ℝ)^(0.996:ℝ) ≤ (P:ℝ)^(0.5:ℝ)*(P:ℝ)^(0.49886:ℝ) := by
      rw [← Real.rpow_add hp']
      exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
    have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpA hκ.le) (radius_pos hp).le
    have he := mul_le_mul_of_nonneg_left (hh.trans (derivative_product hp)) hK₀
    dsimp only [A]
    linarith only [he]
  have hDres : (L:ℝ)*radius P^2*D = 11*((L:ℝ)/kStar P)*residualScale P := by
    dsimp only [D]
    rw [show (L:ℝ)*radius P^2*(11*kappa P) = 11*(L:ℝ)*(radius P^2*kappa P) by ring,
      upper_product hp']
    ring
  rw [spread_inverse hp']
  unfold errorScale
  change (∫ x in (0:ℝ)..1, |a x|)+1536*residualScale P+
    90*(radius P*A+unitSlope*(L:ℝ)*radius P^2*D) ≤ _
  rw [show unitSlope*(L:ℝ)*radius P^2*D = unitSlope*((L:ℝ)*radius P^2*D) by ring,hDres]
  have hr : 0 ≤ residualScale P := by unfold residualScale; positivity
  have hl : 0 ≤ (L:ℝ)/kStar P := div_nonneg (Nat.cast_nonneg _) (kStar_pos hp').le
  have hpos := mul_nonneg (mul_nonneg (show 0 ≤ 1536+90*K by positivity) hl) hr
  have hpos' := mul_nonneg (show 0 ≤ 990*unitSlope by positivity) hr
  dsimp only [C₀]
  nlinarith only [hAres,hmass,hpos,hpos']

end KAM.III.Bright
