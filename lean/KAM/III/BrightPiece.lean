import KAM.III.BrightPolynomial
import KAM.III.BrightLayer

/-! Geometry and integrated variation on a retained subinterval. -/
noncomputable section
namespace KAM.III.Bright
open Set MeasureTheory Polynomial

theorem retained_band {p : ℝ[X]} {a b T x : ℝ} {g : ℝ → ℝ} (hT : 0 < T)
    (hfree : ∀ u ∈ Ioo a b, u ∉ levelCuts p T)
    (he : ∀ u ∈ Icc a b, |g u-p.eval u| ≤ T/4)
    (hx : x ∈ Icc a b) (hne : weight g T x ≠ 0) :
    ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
      (∀ u ∈ Icc a b, 5*T/4 ≤ σ*g u ∧ σ*g u ≤ 29*T/4) ∧
      ∀ u ∈ Icc a b, |p.eval u| ≤ 7*T := by
  obtain ⟨hlo,hhi⟩ := weight_support g hT hne
  have hdiff₁ := (abs_sub_abs_le_abs_sub (g x) (p.eval x)).trans (he x hx)
  have hdiff₂ := (abs_sub_abs_le_abs_sub (p.eval x) (g x)).trans
    (by simpa only [abs_sub_comm (p.eval x) (g x)] using he x hx)
  obtain ⟨σ,hσ,hp⟩ := levelCuts_band hT hfree hx (by linarith only [hlo,hdiff₁,hT])
    (by linarith only [hhi,hdiff₂,hT])
  have hs : |σ| = 1 := by rcases hσ with rfl|rfl <;> norm_num
  refine ⟨σ,hσ,?_,?_⟩
  · intro u hu
    have hdiff : |σ*g u-σ*p.eval u| ≤ T/4 := by
      rw [← mul_sub,abs_mul,hs,one_mul]
      exact he u hu
    have hh := abs_le.mp hdiff
    exact ⟨by linarith [ (hp u hu).1,hh.1 ],by linarith [ (hp u hu).2,hh.2 ]⟩
  · intro u hu
    have hh := hp u hu
    rcases hσ with rfl|rfl
    · rw [one_mul] at hh
      exact (abs_of_nonneg (by linarith [hh.1])).trans_le hh.2
    · rw [neg_one_mul] at hh
      exact (abs_of_nonpos (by linarith [hh.1])).trans_le hh.2

theorem signed_band_halo {g : ℝ → ℝ} {a b e T σ : ℝ} (hab : a ≤ b) (he : 0 ≤ e)
    (_hT : 0 < T) (hσ : σ=1 ∨ σ= -1)
    (hband : ∀ u ∈ Icc a b, 5*T/4 ≤ σ*g u ∧ σ*g u ≤ 29*T/4)
    (hclose : ∀ u v, |u-v| ≤ e → |g u-g v| ≤ T/4) :
    ∀ u ∈ Icc (a-e) (b+e), T ≤ σ*g u ∧ σ*g u ≤ 10*T := by
  intro u hu
  have hx : ∃ v ∈ Icc a b, |u-v| ≤ e := by
    by_cases hl : u < a
    · exact ⟨a,⟨le_rfl,hab⟩,by rw [abs_of_nonpos (by linarith)]; linarith [hu.1]⟩
    by_cases hr : b < u
    · exact ⟨b,⟨hab,le_rfl⟩,by rw [abs_of_nonneg (by linarith)]; linarith [hu.2]⟩
    · exact ⟨u,⟨le_of_not_gt hl,le_of_not_gt hr⟩,by simpa using he⟩
  obtain ⟨v,hv,hv'⟩ := hx
  have hs : |σ| = 1 := by rcases hσ with rfl|rfl <;> norm_num
  have hd := abs_le.mp (show |σ*g u-σ*g v| ≤ T/4 by
    rw [← mul_sub,abs_mul,hs,one_mul]
    exact hclose u v hv')
  exact ⟨by linarith [ (hband v hv).1,hd.1 ],by linarith [ (hband v hv).2,hd.2 ]⟩

theorem retained_variation {p : ℝ[X]} {g dg : ℝ → ℝ} {a b K T E : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hT : 0 < T)
    (hχ : ∀ x, |deriv χ x| ≤ K) (hg : ∀ u, HasDerivAt g (dg u) u)
    (hdg : Continuous dg) (hfree : ∀ u ∈ Ioo a b, u ∉ rootCuts p.derivative)
    (hpoly : ∀ u ∈ Icc a b, |p.eval u| ≤ 7*T)
    (hErr : ∀ u ∈ Icc a b, |dg u-p.derivative.eval u| ≤ E)
    (hE : (b-a)*E ≤ T/4) :
    (∫ u in a..b, |deriv (weight g T) u|) ≤ 29*K := by
  have hcap (u : ℝ) (hu : u ∈ Icc a b) : |dg u| ≤ |p.derivative.eval u|+E := by
    have hh := abs_add_le (dg u-p.derivative.eval u) (p.derivative.eval u)
    rw [sub_add_cancel] at hh
    exact hh.trans (by linarith only [hErr u hu])
  have hb := polynomial_arc_variation hab hfree hpoly
  have hwi : Continuous (deriv (weight g T)) := by
    have he : deriv (weight g T) = weightDeriv g dg T :=
      funext fun u => (weight_hasDeriv hg T u).deriv
    rw [he]
    have hc := continuous_iff_continuousAt.mpr fun u => (hg u).continuousAt
    exact ((cutoff_deriv_continuous.comp (hc.div_const T)).mul (hdg.div_const T)).sub
      ((cutoff_deriv_continuous.comp (hc.div_const (2*T))).mul (hdg.div_const (2*T)))
  have hc : IntervalIntegrable (fun u => |p.derivative.eval u|) volume a b :=
    p.derivative.continuous.abs.intervalIntegrable _ _
  have hC : 0 ≤ 2*K/T := by positivity
  have hi := intervalIntegral.integral_mono_on hab (hwi.abs.intervalIntegrable (μ:=volume) a b)
    ((hc.add intervalIntegrable_const).const_mul (2*K/T))
    (fun u hu => ((weight_hasDeriv hg T u).deriv ▸ weightDeriv_bound hK hT hχ u).trans
      (mul_le_mul_of_nonneg_left (hcap u hu) hC))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hc intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at hi
  refine hi.trans ((mul_le_mul_of_nonneg_left (show (∫ u in a..b, |p.derivative.eval u|)+(b-a)*E ≤
    29*T/2 by linarith only [hb,hE,hT]) hC).trans_eq ?_)
  field_simp [hT.ne']

end KAM.III.Bright
