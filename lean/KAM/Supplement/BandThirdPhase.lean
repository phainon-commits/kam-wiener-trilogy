import KAM.Supplement.BandVariation
import KAM.II.PureOscillatory

/-! A uniform third-derivative estimate with arbitrary affine and
quadratic terms in the phase. -/
noncomputable section
namespace KAM.Supplement
open KAM.I.Strip KAM.II KAM.II.Packet Set MeasureTheory
open scoped ComplexConjugate

theorem band_waveR_neg (x : ℝ) : waveR (-x) = conj (waveR x) := by
  simp only [waveR,wave,Complex.ofReal_neg,mul_neg,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,← mode_flip]
  rw [mode_neg_lag,neg_mul]

theorem band_integral_conj {a b : ℝ} (hab : a≤b) (f : ℝ → ℂ) :
    (∫ x in a..b, conj (f x)) = conj (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  exact integral_conj

private theorem band_level_cut {a b z : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Continuous g) (hm : MonotoneOn g (Icc a b)) :
    ∃ c ∈ Icc a b, (c=a ∨ ∀ x ∈ Icc a c, g x ≤ z) ∧
      (c=b ∨ ∀ x ∈ Icc c b, z ≤ g x) := by
  by_cases ha : z ≤ g a
  · refine ⟨a,⟨le_rfl,hab⟩,Or.inl rfl,Or.inr fun x hx => ?_⟩
    exact ha.trans (hm ⟨le_rfl,hab⟩ hx hx.1)
  by_cases hb : g b ≤ z
  · refine ⟨b,⟨hab,le_rfl⟩,Or.inr (fun x hx => ?_),Or.inl rfl⟩
    exact (hm hx ⟨hab,le_rfl⟩ hx.2).trans hb
  obtain ⟨c,hc,h⟩ := intermediate_value_Icc hab hg.continuousOn
    (show z ∈ Icc (g a) (g b) from ⟨le_of_not_ge ha,le_of_not_ge hb⟩)
  refine ⟨c,hc,Or.inr (fun x hx => ?_),Or.inr (fun x hx => ?_)⟩
  · rw [← h]
    exact hm ⟨hx.1,hx.2.trans hc.2⟩ hc hx.2
  · rw [← h]
    exact hm hc ⟨hc.1.trans hx.1,hx.2⟩ hx.1

theorem band_third_phase_positive {a b Λ μ : ℝ} (hab : a ≤ b) (hΛ : 0 < Λ) (hμ : 0 < μ)
    {φ p dp ddp : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (p x) x) (hp : ∀ x, HasDerivAt p (dp x) x)
    (hd : ∀ x, HasDerivAt dp (ddp x) x) (hPos : ∀ x ∈ Icc a b, Λ ≤ ddp x) :
    ‖∫ x in a..b, waveR (φ x)‖ ≤
      2*(Real.pi+(2+Real.pi)/‖mode 1‖)/μ + 2*μ^2/Λ := by
  let U : ℝ → ℂ := fun x => waveR (φ x)
  let C := (Real.pi+(2+Real.pi)/‖mode 1‖)/μ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc : Continuous dp := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hU : Continuous U := (wave_continuous 1).comp
    (continuous_iff_continuousAt.mpr (fun x => (hφ x).continuousAt))
  have hDiff (x : ℝ) : HasDerivAt (fun t => dp t-Λ*t) (ddp x-Λ) x := by
    change HasDerivAt (dp - fun t => Λ*t) (ddp x-Λ) x
    simpa only [id_eq, mul_one] using (hd x).sub ((hasDerivAt_id x).const_mul Λ)
  have hMono : MonotoneOn (fun x => dp x-Λ*x) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hc.sub (continuous_const.mul continuous_id)).continuousOn
      (fun x _ => (hDiff x).differentiableAt.differentiableWithinAt)
    intro x hx
    change 0≤deriv (fun t => dp t-Λ*t) x
    rw [(hDiff x).deriv]
    rw [interior_Icc] at hx
    exact sub_nonneg.mpr (hPos x ⟨hx.1.le,hx.2.le⟩)
  have hinc (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      Λ*(y-x) ≤ dp y-dp x := by nlinarith only [hMono hx hy hxy]
  have hdp : MonotoneOn dp (Icc a b) := by
    intro x hx y hy hxy
    exact sub_nonneg.mp ((mul_nonneg hΛ.le (sub_nonneg.mpr hxy)).trans (hinc x y hx hy hxy))
  obtain ⟨c,hc',hcl,hcr⟩ := band_level_cut hab hc hdp (z := -(μ^2))
  obtain ⟨d,hd',hdl,hdr⟩ := band_level_cut hab hc hdp (z := μ^2)
  have hcd : c ≤ d := by
    by_contra! hdc
    obtain ⟨x,hx₁,hx₂⟩ := exists_between hdc
    have hleft := hcl.resolve_left (ne_of_gt (hd'.1.trans_lt hdc)) x ⟨hd'.1.trans hx₁.le,hx₂.le⟩
    have hright := hdr.resolve_left (ne_of_lt (hdc.trans_le hc'.2)) x ⟨hx₁.le,hx₂.le.trans hc'.2⟩
    nlinarith only [hleft,hright,sq_pos_of_pos hμ]
  have hlen : d-c ≤ 2*μ^2/Λ := by
    by_cases he : c=d
    · rw [he,sub_self]; positivity
    have hcd' := lt_of_le_of_ne hcd he
    have hLow := hcr.resolve_left (ne_of_lt (hcd'.trans_le hd'.2)) c ⟨le_rfl,hc'.2⟩
    have hHigh := hdl.resolve_left (ne_of_gt (hc'.1.trans_lt hcd')) d ⟨hd'.1,le_rfl⟩
    exact (le_div_iff₀ hΛ).mpr (by nlinarith only [hLow,hHigh,hinc c d hc' hd' hcd])
  have hLeft : ‖∫ x in a..c, U x‖ ≤ C := by
    rcases hcl with rfl|hl
    · simp only [intervalIntegral.integral_same,norm_zero]; exact hC
    have h := Pure.phase_arc a c μ hc'.1 hμ (-φ) (-p) (-dp)
      (fun x => (hφ x).neg) (fun x => (hp x).neg) hc.neg
      (fun x hx => le_neg.mpr (hl x hx))
    have hEq (x : ℝ) : waveR ((-φ) x) = conj (U x) := band_waveR_neg (φ x)
    simp_rw [hEq] at h
    simpa only [band_integral_conj hc'.1,Complex.norm_conj,C] using h
  have hRight : ‖∫ x in d..b, U x‖ ≤ C := by
    rcases hdr with rfl|hr
    · simp only [intervalIntegral.integral_same,norm_zero]; exact hC
    exact Pure.phase_arc d b μ hd'.2 hμ φ p dp hφ hp hc hr
  have hMiddle : ‖∫ x in c..d, U x‖ ≤ 2*μ^2/Λ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
      (C := 1) (f := U) (fun x _ => (waveR_norm _).le)
    rw [abs_of_nonneg (sub_nonneg.mpr hcd),one_mul] at h
    exact h.trans hlen
  change ‖∫ x in a..b, U x‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hU.intervalIntegrable a d) (hU.intervalIntegrable d b),
    ← intervalIntegral.integral_add_adjacent_intervals (hU.intervalIntegrable a c) (hU.intervalIntegrable c d)]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hLeft hMiddle))
    hRight).trans_eq (by dsimp [C]; ring))

theorem band_third_phase {a b Λ μ : ℝ} (hab : a ≤ b) (hΛ : 0 < Λ) (hμ : 0 < μ)
    {φ p dp ddp : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (p x) x) (hp : ∀ x, HasDerivAt p (dp x) x)
    (hd : ∀ x, HasDerivAt dp (ddp x) x)
    (hSign : (∀ x ∈ Icc a b, Λ ≤ ddp x) ∨ (∀ x ∈ Icc a b, ddp x≤ -Λ)) :
    ‖∫ x in a..b, waveR (φ x)‖ ≤
      2*(Real.pi+(2+Real.pi)/‖mode 1‖)/μ + 2*μ^2/Λ := by
  rcases hSign with h|h
  · exact band_third_phase_positive hab hΛ hμ hφ hp hd h
  · have h' := band_third_phase_positive hab hΛ hμ
      (fun x => (hφ x).neg) (fun x => (hp x).neg) (fun x => (hd x).neg)
      (fun x hx => le_neg.mpr (h x hx))
    simpa only [Pi.neg_apply,band_waveR_neg,band_integral_conj hab,Complex.norm_conj] using h'

end KAM.Supplement
