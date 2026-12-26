import KAM.III.ProfileTransitionRealError
import KAM.III.PositiveTransitionScale

/-! The transition estimate on the retained output rows of an actual lift. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip KAM.II.Packet

theorem transition_lift_retained (p : Phase) {h h₀ d dd ddd R : ℝ → ℝ}
    (h₀₁ : ∀ x, HasDerivAt h₀ (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hdd : ∀ x, HasDerivAt dd (ddd x) x) (hper : ∀ x, h₀ (x+1) = h₀ x+1)
    (hR : Continuous R) {L P H : ℕ} (hP : 0 < P) (hH : 0 < H) (Q : ℤ)
    {C₁ C₂ C₃ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃)
    (hL : (L:ℝ) ≤ C₁*(P:ℝ)^(1.72:ℝ))
    (hjet : ∀ x, |ddd x| ≤ C₂*(P:ℝ)^(0.8451:ℝ))
    (hcard : ((Finset.Icc (-(2*(H:ℤ))) (2*(H:ℤ))).card:ℝ) ≤ C₃*(P:ℝ)^(0.001:ℝ))
    {T x ε e : ℝ} (hT : 0 < T) (hx : 0 ≤ x) (hx' : x ≤ 1) (hε : 0 ≤ ε)
    (hp : 2*Real.pi*p.cost/T ≤ (1+ε)*x) (he : 0 ≤ e) (heR : ∀ y, |R y| ≤ e)
    (hsplit : ∀ y, 2*Real.pi*(L:ℝ)*(h y-h₀ y) = p.val ((P:ℝ)*y)+R y) :
    let δ := (50*C₃+2*unitSlope*C₃*C₁*C₂)*(P:ℝ)^(-0.009:ℝ)
    (1-x)*(∑ l ∈ Finset.Icc (-(H:ℤ)) H, w l *
      ‖Positive.coefficient h (fun _ => 1) L (Positive.row P Q l)‖) ≤
      C T+(δ+ε+δ*ε)*mass+mass*(2*(p.cost^2+p.cost)/H+e) := by
  let δ := (50*C₃+2*unitSlope*C₃*C₁*C₂)*(P:ℝ)^(-0.009:ℝ)
  let f := fun y => waveR ((L:ℝ)*h₀ y)
  let g := fun y => phaseExp p ((P:ℝ)*y)*f y
  let F := fun y => f y*Complex.exp (((p.val ((P:ℝ)*y)+R y:ℝ):ℂ)*Complex.I)
  let I := Finset.Icc (-(H:ℤ)) (H:ℤ)
  have hcont : Continuous h₀ := continuous_iff_continuousAt.mpr fun y => (h₀₁ y).continuousAt
  have hf : Continuous f := (wave_continuous 1).comp (continuous_const.mul hcont)
  have hf₁ (y : ℝ) : ‖f y‖ ≤ 1 := (wave_real _ _).le
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity [show 0 ≤ unitSlope from norm_nonneg _]
  have hband := Positive.transition_short_bound h₀₁ hd hdd hper h₁ h₂ h₃ hP hL hjet Q
    (Finset.Icc (-(2*(H:ℤ))) (2*(H:ℤ))) hcard
  have hnormal (U : ℝ → ℝ) (n : ℤ) :
      Positive.coefficient U (fun _ => 1) L (Positive.row P Q n) =
        unitCoeff (fun y => waveR ((L:ℝ)*U y)) (Q+n*P) := by
    simp only [Positive.coefficient,Positive.integrand,Positive.row,unitCoeff,
      Complex.ofReal_one,one_mul,mul_comm (P:ℤ) n]
  simp_rw [hnormal] at hband
  have hmain := transition_profile_convolution p f hf hf₁ P Q hH hT hx hx' hε hδ hp hband
  have hFeq (y : ℝ) : waveR ((L:ℝ)*h y) = F y := by
    unfold F f waveR wave mode
    push_cast
    rw [← Complex.exp_add]
    congr 1
    have hh := congrArg (fun x : ℝ => (x:ℂ)) (hsplit y)
    push_cast at hh
    linear_combination Complex.I*hh
  simp_rw [hnormal,hFeq]
  have hr (l : ℤ) : ‖unitCoeff F (Q+l*P)‖ ≤ ‖unitCoeff g (Q+l*P)‖+e := by
    have hb := phase_error_coefficient p f R hf hR hf₁ P (Q+l*P) heR
    have hc := norm_sub_norm_le (unitCoeff F (Q+l*P)) (unitCoeff g (Q+l*P))
    change ‖unitCoeff F (Q+l*P)-unitCoeff g (Q+l*P)‖ ≤ e at hb
    linarith only [hb,hc]
  have hsum : (∑ l ∈ I, w l*‖unitCoeff F (Q+l*P)‖) ≤
      ∑ l ∈ I, w l*(‖unitCoeff g (Q+l*P)‖+e) :=
    Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hr l) (weight_nonneg l)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul] at hsum
  have hm : (∑ l ∈ I, w l) ≤ mass := weight_summable.sum_le_tsum I (fun l _ => weight_nonneg l)
  have hm₀ : 0 ≤ ∑ l ∈ I, w l := Finset.sum_nonneg fun l _ => weight_nonneg l
  have hE : (1-x)*((∑ l ∈ I, w l)*e) ≤ mass*e :=
    (mul_le_mul_of_nonneg_right (show 1-x ≤ 1 by linarith) (mul_nonneg hm₀ he)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hm he)
  have hi := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hx')
  rw [mul_add] at hi
  change (1-x)*(∑ l ∈ I, w l*‖unitCoeff g (Q+l*P)‖) ≤ _ at hmain
  change (1-x)*(∑ l ∈ I, w l*‖unitCoeff F (Q+l*P)‖) ≤
    C T+(δ+ε+δ*ε)*mass+mass*(2*(p.cost^2+p.cost)/H+e)
  rw [mul_add]
  linarith only [hi,hmain,hE]

end KAM.III.Profile
