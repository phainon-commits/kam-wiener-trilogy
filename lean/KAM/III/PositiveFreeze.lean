import KAM.III.PositiveSampling

/-! Freezing the lift at the center of a window. -/
noncomputable section
namespace KAM.III.Positive
open KAM.I.Strip KAM.II.Packet MeasureTheory Set

def remainder (L : ℕ) (H d : ℝ → ℝ) (ell x z : ℝ) : ℝ :=
  (L:ℝ)*(H (x+ell*z)-H x-ell*z*d x)

def remainderD (L : ℕ) (d : ℝ → ℝ) (ell x z : ℝ) : ℝ :=
  (L:ℝ)*ell*(d (x+ell*z)-d x)

def frozen (L : ℕ) (H d a : ℝ → ℝ) (ell x z : ℝ) : ℂ :=
  (a (x+ell*z) : ℂ)*waveR (remainder L H d ell x z)

def frozenD (L : ℕ) (H d a da : ℝ → ℝ) (ell x z : ℝ) : ℂ :=
  ((ell*da (x+ell*z):ℝ):ℂ)*waveR (remainder L H d ell x z) +
  (a (x+ell*z):ℂ)*(mode 1*(remainderD L d ell x z:ℂ)*waveR (remainder L H d ell x z))

def windowError (L : ℕ) (H d a : ℝ → ℝ) (ell x z : ℝ) : ℂ :=
  bumpC z * (frozen L H d a ell x z - (a x : ℂ))

def windowErrorD (L : ℕ) (H d a da : ℝ → ℝ) (ell x z : ℝ) : ℂ :=
  (bumpD z:ℂ)*(frozen L H d a ell x z - (a x:ℂ)) + bumpC z*frozenD L H d a da ell x z

theorem affine_deriv (ell x z : ℝ) :
    HasDerivAt (fun z => x+ell*z) ell z := by
  simpa only [id_eq,mul_one] using ((hasDerivAt_id z).const_mul ell).const_add x

theorem remainder_deriv {L : ℕ} {H d : ℝ → ℝ}
    (hH : ∀ x, HasDerivAt H (d x) x) (ell x z : ℝ) :
    HasDerivAt (remainder L H d ell x) (remainderD L d ell x z) z := by
  have h := (((hH (x+ell*z)).comp z (affine_deriv ell x z)).sub_const (H x)).sub
    (((hasDerivAt_id z).const_mul ell).mul_const (d x))
  convert h.const_mul (L:ℝ) using 1 <;> first | rfl | (unfold remainderD; ring)

theorem frozen_deriv {L : ℕ} {H d a da : ℝ → ℝ}
    (hH : ∀ x, HasDerivAt H (d x) x) (ha : ∀ x, HasDerivAt a (da x) x)
    (ell x z : ℝ) :
    HasDerivAt (frozen L H d a ell x) (frozenD L H d a da ell x z) z := by
  convert (ofReal_deriv ((ha (x+ell*z)).comp z (affine_deriv ell x z))).mul
    (waveR_deriv (remainder_deriv (L:=L) hH ell x z)) using 1 <;>
      first | rfl | (unfold frozenD; rw [mul_comm ell (da (x+ell*z))]; rfl)

theorem windowError_deriv {L : ℕ} {H d a da : ℝ → ℝ}
    (hH : ∀ x, HasDerivAt H (d x) x) (ha : ∀ x, HasDerivAt a (da x) x)
    (ell x z : ℝ) :
    HasDerivAt (windowError L H d a ell x) (windowErrorD L H d a da ell x z) z :=
  (ofReal_deriv (bump_deriv z)).mul ((frozen_deriv (L:=L) hH ha ell x z).sub_const _)

theorem windowErrorD_continuous {L : ℕ} {H d a da : ℝ → ℝ}
    (hH : Continuous H) (hd : Continuous d) (ha : Continuous a) (hda : Continuous da)
    (ell x : ℝ) : Continuous (windowErrorD L H d a da ell x) := by
  have hx : Continuous (fun z : ℝ => x+ell*z) := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous (remainder L H d ell x) :=
    continuous_const.mul (((hH.comp hx).sub continuous_const).sub
      ((continuous_const.mul continuous_id).mul continuous_const))
  have hRD : Continuous (remainderD L d ell x) :=
    continuous_const.mul ((hd.comp hx).sub continuous_const)
  have hw : Continuous (fun z => waveR (remainder L H d ell x z)) := (wave_continuous 1).comp hR
  have hF : Continuous (frozen L H d a ell x) :=
    (Complex.continuous_ofReal.comp (ha.comp hx)).mul hw
  have hFD : Continuous (frozenD L H d a da ell x) :=
    ((Complex.continuous_ofReal.comp (continuous_const.mul (hda.comp hx))).mul hw).add
      ((Complex.continuous_ofReal.comp (ha.comp hx)).mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp hRD)).mul hw))
  exact ((Complex.continuous_ofReal.comp bumpD_continuous).mul (hF.sub continuous_const)).add
    ((Complex.continuous_ofReal.comp bump_continuous).mul hFD)

def errorScale (L : ℕ) (ell A K : ℝ) : ℝ :=
  ell*A + unitSlope*(L:ℝ)*ell^2*K

theorem window_error_bound {L : ℕ} {H d dd a da : ℝ → ℝ}
    (hH : ∀ x, HasDerivAt H (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (ha : ∀ x, HasDerivAt a (da x) x) (hda : Continuous da)
    {ell A K : ℝ} (hell : 0 ≤ ell) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hsize : ∀ x, |a x| ≤ 1) (hAsup : ∀ x, |da x| ≤ A)
    (hcurv : ∀ u, (∃ q ∈ tsupport a, |u-q| ≤ 2*ell) → |dd u| ≤ K)
    (x : ℝ) {T : ℝ} (hT : 1 ≤ T) (β : ℝ) (S : Finset ℤ) :
    ∑ j ∈ S, ‖sample (windowError L H d a ell x) (freq T β j)‖ ≤
      90*errorScale L ell A K := by
  let E := errorScale L ell A K
  have hE : 0 ≤ E := by dsimp [E,errorScale,unitSlope]; positivity
  by_cases hhit : ∃ z : ℝ, |z| ≤ 1 ∧ x+ell*z ∈ tsupport a
  · obtain ⟨z₀,hz₀,hnear⟩ := hhit
    have hdd (z : ℝ) (hz : |z| ≤ 1) : |dd (x+ell*z)| ≤ K := by
      refine hcurv _ ⟨x+ell*z₀,hnear,?_⟩
      rw [show x+ell*z-(x+ell*z₀) = ell*(z-z₀) by ring,abs_mul,abs_of_nonneg hell]
      have h := abs_sub_le z 0 z₀
      simp only [sub_zero,zero_sub,abs_neg] at h
      exact (mul_le_mul_of_nonneg_left (h.trans (show |z|+|z₀| ≤ 2 by linarith)) hell).trans_eq
        (mul_comm _ _)
    have hdelt (z : ℝ) (hz : |z| ≤ 1) : |d (x+ell*z)-d x| ≤ ell*K := by
      have h := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f:=fun z => d (x+ell*z)) (f':=fun z => dd (x+ell*z)*ell) (C:=ell*K)
        (fun y _ => ((hd (x+ell*y)).comp y (affine_deriv ell x y)).hasDerivWithinAt)
        (fun y hy => by
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hell,mul_comm ell K]
          exact mul_le_mul_of_nonneg_right (hdd y (abs_le.mpr hy)) hell)
        (show (0:ℝ) ∈ Icc (-1) 1 by norm_num) (abs_le.mp hz)
      simp only [mul_zero,add_zero,Real.norm_eq_abs,sub_zero] at h
      exact h.trans (mul_le_of_le_one_right (mul_nonneg hell hK) hz)
    have hDrv (z : ℝ) (hz : |z| ≤ 1) : ‖frozenD L H d a da ell x z‖ ≤ E := by
      unfold frozenD
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, waveR_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hell]
      rw [show ‖mode 1‖ = unitSlope by rfl]
      have hφ : |remainderD L d ell x z| ≤ (L:ℝ)*ell*(ell*K) := by
        unfold remainderD
        rw [abs_mul,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg L) hell)]
        exact mul_le_mul_of_nonneg_left (hdelt z hz) (mul_nonneg (Nat.cast_nonneg L) hell)
      calc
        _ ≤ ell*A + 1*(unitSlope*((L:ℝ)*ell*(ell*K))) :=
          add_le_add (mul_le_mul_of_nonneg_left (hAsup _) hell)
            (mul_le_mul (hsize _) (mul_le_mul_of_nonneg_left hφ (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (abs_nonneg _)) zero_le_one)
        _ = E := by dsimp [E,errorScale]; ring
    have hFrozen (z : ℝ) (hz : |z| ≤ 1) :
        ‖frozen L H d a ell x z - (a x : ℂ)‖ ≤ E := by
      have h := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y _ => (frozen_deriv (L:=L) hH ha ell x y).hasDerivWithinAt)
        (fun y hy => hDrv y (abs_le.mpr hy)) (show (0:ℝ) ∈ Icc (-1) 1 by norm_num) (abs_le.mp hz)
      have hz₀' : frozen L H d a ell x 0 = (a x : ℂ) := by simp [frozen,remainder,waveR]
      rw [hz₀', Real.norm_eq_abs, sub_zero] at h
      exact h.trans (mul_le_of_le_one_right hE hz)
    have h₀ (z : ℝ) (hz : |z| ≤ 1) : ‖windowError L H d a ell x z‖ ≤ E := by
      rw [windowError,norm_mul,bumpC,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (bump_nonneg z)]
      exact (mul_le_mul (bump_bounds z hz).1 (hFrozen z hz) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have h₁ (z : ℝ) (hz : |z| ≤ 1) : ‖windowErrorD L H d a da ell x z‖ ≤ 5*E := by
      unfold windowErrorD
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul,bumpC,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bump_nonneg z)]
      calc
        _ ≤ 4*E + 1*E := add_le_add
          (mul_le_mul (bump_bounds z hz).2.1 (hFrozen z hz) (norm_nonneg _) (by norm_num))
          (mul_le_mul (bump_bounds z hz).1 (hDrv z hz) (norm_nonneg _) zero_le_one)
        _ = _ := by ring
    have hc (f df : ℝ → ℝ) (hf : ∀ z, HasDerivAt f (df z) z) : Continuous f :=
      continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
    have hz0 : windowError L H d a ell x (-1) = 0 := by simp [windowError,bumpC,bump_endpoints.1]
    have hz1 : windowError L H d a ell x 1 = 0 := by simp [windowError,bumpC,bump_endpoints.2.1]
    exact (sample_sum (windowError_deriv hH ha ell x)
      (windowErrorD_continuous (hc _ _ hH) (hc _ _ hd) (hc _ _ ha) hda ell x) hz0 hz1
      hE (by positivity) h₀ h₁ hT β S).trans_eq (by dsimp [E]; ring)
  · have hzero (z : ℝ) (hz : |z| ≤ 1) : a (x+ell*z) = 0 := by
      by_contra h
      exact hhit ⟨z,hz,subset_closure (show x+ell*z ∈ Function.support a from h)⟩
    have hx : a x = 0 := by simpa using hzero 0 (by norm_num)
    have hnorm (j : ℤ) : ‖sample (windowError L H d a ell x) (freq T β j)‖ ≤ 0 := by
      simpa using sample_length 0 (f := windowError L H d a ell x)
        (fun z hz => by simp [windowError,frozen,hzero z hz,hx]) (freq T β j)
    have hsum := Finset.sum_le_sum (s:=S) (fun j _ => hnorm j)
    rw [Finset.sum_const_zero] at hsum
    exact hsum.trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 90) hE)

end KAM.III.Positive
